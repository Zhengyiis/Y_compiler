(* Inlining heuristic:
   - Only inline leaf functions (no function calls in body)
   - Cost = (body_size * call_sites)
   - Inline if cost < threshold
   where:
   - body_size = number of AST nodes in function body
   - call_sites = number of times function is called
   - threshold = 20 (adjustable parameter)
*)
open Ast
open Util

let uniquify_variables (prog : program) : program =
  (* Map to track current name for each original variable *)
  let env = ref Symtab.empty in

  (* Get unique name for a variable *)
  let get_unique_name var =
    match Symtab.find_opt var !env with
    | Some unique_name -> unique_name
    | None ->
        let unique_name = gensym var in
        env := Symtab.add var unique_name !env;
        unique_name
  in

  (* Create new scope: save old bindings to restore later *)
  let enter_scope vars =
    let old_bindings =
      List.map (fun var -> (var, Symtab.find_opt var !env)) vars
    in
    (* Return function to restore old scope *)
    fun () ->
      List.iter
        (fun (var, old_binding) ->
          match old_binding with
          | Some name -> env := Symtab.add var name !env
          | None -> env := Symtab.remove var !env)
        old_bindings
  in

  (* Recursively rename variables in expression *)
  let rec uniquify_expr = function
    | Var x -> Var (get_unique_name x)
    | Let (x, e1, e2) ->
        let e1' = uniquify_expr e1 in
        let restore = enter_scope [ x ] in
        let unique_x = gensym x in
        env := Symtab.add x unique_x !env;
        let e2' = uniquify_expr e2 in
        restore ();
        Let (unique_x, e1', e2')
    | If (e1, e2, e3) ->
        If (uniquify_expr e1, uniquify_expr e2, uniquify_expr e3)
    | Call (f, args) -> Call (f, List.map uniquify_expr args)
    | Prim0 p -> Prim0 p
    | Prim1 (p, e) -> Prim1 (p, uniquify_expr e)
    | Prim2 (p, e1, e2) -> Prim2 (p, uniquify_expr e1, uniquify_expr e2)
    | Do exps -> Do (List.map uniquify_expr exps)
    | Num n -> Num n
    | True -> True
    | False -> False
    | Nil -> Nil
  in

  (* Uniquify a function definition *)
  let uniquify_defn defn =
    let restore = enter_scope defn.args in
    let unique_args = List.map gensym defn.args in
    List.iter2
      (fun arg unique_arg -> env := Symtab.add arg unique_arg !env)
      defn.args unique_args;
    let body' = uniquify_expr defn.body in
    restore ();
    {
      name = defn.name;
      (* Function names stay the same *)
      args = unique_args;
      body = body';
    }
  in

  (* Transform the whole program *)
  { defns = List.map uniquify_defn prog.defns; body = uniquify_expr prog.body }

let propagate_constants (prog : program) : program =
  (* Create environment to track constant values *)
  let const_env = ref Symtab.empty in
  let rec fold : expr -> expr = function
    | Var x -> (
        match Symtab.find_opt x !const_env with
        | Some n -> Num n
        | None -> Var x)
    | Num n -> Num n
    | Prim1 (Add1, e) -> (
        let e = fold e in
        match e with Num n -> Num (n + 1) | _ -> Prim1 (Add1, e))
    | Prim1 (Sub1, e) -> (
        let e = fold e in
        match e with Num n -> Num (n - 1) | _ -> Prim1 (Sub1, e))
    | Prim1 (p, e) -> Prim1 (p, fold e)
    | If (e1, e2, e3) -> (
        let e1 = fold e1 in
        let e2 = fold e2 in
        let e3 = fold e3 in
        match (e1, e2, e3) with
        | True, _, _ -> e2
        | False, _, _ -> e3
        | _ -> If (e1, e2, e3))
    | Prim2 (Plus, e1, e2) -> (
        let e1 = fold e1 in
        let e2 = fold e2 in
        match (e1, e2) with
        | Num x, Num y -> Num (x + y)
        | _ -> Prim2 (Plus, e1, e2))
    | Prim2 (Minus, e1, e2) -> (
        let e1 = fold e1 in
        let e2 = fold e2 in
        match (e1, e2) with
        | Num x, Num y -> Num (x - y)
        | _ -> Prim2 (Minus, e1, e2))
    | Prim2 (Lt, e1, e2) -> (
        let e1 = fold e1 in
        let e2 = fold e2 in
        match (e1, e2) with
        | Num x, Num y -> if x < y then True else False
        | _ -> Prim2 (Lt, e1, e2))
    | Prim2 (Eq, e1, e2) -> (
        let e1 = fold e1 in
        let e2 = fold e2 in
        match (e1, e2) with
        | Num x, Num y -> if x = y then True else False
        | _ -> Prim2 (Eq, e1, e2))
    | Prim2 (p, e1, e2) -> Prim2 (p, fold e1, fold e2)
    | Let (v, e, b) -> (
        let e = fold e in
        match e with
        | Num n ->
            const_env := Symtab.add v n !const_env;
            fold b
        | _ ->
            let b = fold b in
            Let (v, e, b))
    | e -> e
  in
  {
    body = fold prog.body;
    defns =
      List.map
        (fun { name; args; body } -> { name; args; body = fold body })
        prog.defns;
  }

(* Task 3b *)
(* Helper function to count call sites of a function within an expression *)
let rec count_calls (fname : string) (expr : expr) : int =
  match expr with
  | Call (f, args) ->
      (* Count direct calls to the function *)
      (if f = fname then 1 else 0)
      + (* Count calls in arguments *)
      List.fold_left (fun acc arg -> acc + count_calls fname arg) 0 args
  | Let (_, e1, e2) -> count_calls fname e1 + count_calls fname e2
  | If (e1, e2, e3) ->
      count_calls fname e1 + count_calls fname e2 + count_calls fname e3
  | Prim1 (_, e) -> count_calls fname e
  | Prim2 (_, e1, e2) -> count_calls fname e1 + count_calls fname e2
  | Do exprs -> List.fold_left (fun acc e -> acc + count_calls fname e) 0 exprs
  | _ -> 0

(* Count total call sites for a function across the whole program *)
let count_call_sites (prog : program) (fname : string) : int =
  (* Count calls in the main body *)
  let body_calls = count_calls fname prog.body in
  (* Count calls in all function definitions *)
  let defn_calls =
    List.fold_left
      (fun acc (defn : defn) -> acc + count_calls fname defn.body)
      0 prog.defns
  in
  body_calls + defn_calls

(* Helper function to compute the size of an expression *)
let rec expr_size (expr : expr) : int =
  match expr with
  | Num _ | Var _ | True | False | Nil -> 1
  | Prim0 _ -> 1
  | Prim1 (_, e) -> 1 + expr_size e
  | Prim2 (_, e1, e2) -> 1 + expr_size e1 + expr_size e2
  | Let (_, e1, e2) -> 1 + expr_size e1 + expr_size e2
  | If (e1, e2, e3) -> 1 + expr_size e1 + expr_size e2 + expr_size e3
  | Call (_, args) ->
      1 + List.fold_left (fun acc arg -> acc + expr_size arg) 0 args
  | Do exprs -> 1 + List.fold_left (fun acc e -> acc + expr_size e) 0 exprs

(* Compute function size *)
let fun_size (defn : defn) : int = expr_size defn.body

(* Function to check if a function is a leaf function (doesn't call other functions) *)
let rec is_leaf_expr (expr : expr) : bool =
  match expr with
  | Call _ -> false (* Contains a function call *)
  | Let (_, e1, e2) -> is_leaf_expr e1 && is_leaf_expr e2
  | If (e1, e2, e3) -> is_leaf_expr e1 && is_leaf_expr e2 && is_leaf_expr e3
  | Prim1 (_, e) -> is_leaf_expr e
  | Prim2 (_, e1, e2) -> is_leaf_expr e1 && is_leaf_expr e2
  | Do exprs -> List.for_all is_leaf_expr exprs
  | _ -> true

let is_leaf_function (defn : defn) : bool = is_leaf_expr defn.body

(* Function to determine if a function should be inlined based on heuristics *)
let should_inline (prog : program) (defn : defn) : bool =
  let size = fun_size defn in
  let calls = count_call_sites prog defn.name in
  let threshold = 20 in
  is_leaf_function defn && size * calls <= threshold

let inline (prog : program) : program =
  let rec inline_calls (expr : expr) (defn : defn) : expr =
    match expr with
    | Call (f, args) when f = defn.name ->
        List.fold_right2
          (fun param arg body -> Let (param, arg, body))
          defn.args args defn.body
    | Let (x, e1, e2) -> Let (x, inline_calls e1 defn, inline_calls e2 defn)
    | If (e1, e2, e3) ->
        If (inline_calls e1 defn, inline_calls e2 defn, inline_calls e3 defn)
    | Prim0 p -> Prim0 p
    | Prim1 (p, e) -> Prim1 (p, inline_calls e defn)
    | Prim2 (p, e1, e2) -> Prim2 (p, inline_calls e1 defn, inline_calls e2 defn)
    | Call (f, args) ->
        Call (f, List.map (fun arg -> inline_calls arg defn) args)
    | Do exprs -> Do (List.map (fun e -> inline_calls e defn) exprs)
    | e -> e
  in

  let inline_function (prog : program) (defn : defn) : program =
    (* Inline in other function bodies *)
    let new_defns =
      List.map
        (fun (d : defn) -> { d with body = inline_calls d.body defn })
        prog.defns
    in
    (* Inline in main body *)
    let new_body = inline_calls prog.body defn in
    (*remove*)
    let new_defns = List.filter (fun d -> d.name <> defn.name) new_defns in
    { defns = new_defns; body = new_body }
  in

  (* Find next function to inline *)
  let find_inline_candidate (prog : program) : defn option =
    List.find_opt (fun defn -> should_inline prog defn) prog.defns
  in

  (* Main inlining loop *)
  let rec inline_loop prog =
    match find_inline_candidate prog with
    | Some defn ->
        (* Found a function to inline, do it and continue *)
        let new_prog = inline_function prog defn in
        inline_loop new_prog
    | None ->
        (* No more functions to inline *)
        prog
  in

  (* Start the inlining process *)
  inline_loop prog

(* let eliminate_common_subexpressions : program -> program = fun p -> p *)
(* Task 3c *)
(* First, let's define a type to represent paths to expressions *)
type path =
  | Root
  | LetL of string * path (* Left side of Let *)
  | LetR of string * path (* Right side of Let *)
  | IfCond of path (* Condition of If *)
  | IfThen of path (* Then branch of If *)
  | IfElse of path (* Else branch of If *)
  | Prim1Path of prim1 * path
  | Prim2L of prim2 * path (* Left arg of Prim2 *)
  | Prim2R of prim2 * path (* Right arg of Prim2 *)
  | DoPath of int * path (* Index in Do list *)
  | CallArg of string * int * path (* Function name, arg index, path *)

(* Find lowest common ancestor of paths *)
let rec lca path1 path2 =
  match (path1, path2) with
  | Root, _ | _, Root -> Root
  | LetL (x1, p1), LetL (x2, p2) when x1 = x2 -> LetL (x1, lca p1 p2)
  | LetR (x1, p1), LetR (x2, p2) when x1 = x2 -> LetR (x1, lca p1 p2)
  | IfCond p1, IfCond p2 -> IfCond (lca p1 p2)
  | IfThen p1, IfThen p2 -> IfThen (lca p1 p2)
  | IfElse p1, IfElse p2 -> IfElse (lca p1 p2)
  | _ -> Root

let rec expr_equal e1 e2 =
  match (e1, e2) with
  | Num n1, Num n2 -> n1 = n2
  | Var x1, Var x2 -> x1 = x2
  | Prim0 p1, Prim0 p2 -> p1 = p2
  | Prim1 (p1, e1), Prim1 (p2, e2) -> p1 = p2 && expr_equal e1 e2
  | Prim2 (p1, e11, e12), Prim2 (p2, e21, e22) ->
      p1 = p2 && expr_equal e11 e21 && expr_equal e12 e22
  | True, True | False, False | Nil, Nil -> true
  | _ -> false

(* Replace expression at a specific path *)
let rec replace_at_path path new_expr expr =
  match (path, expr) with
  | Root, _ -> new_expr
  | LetL (x, p), Let (x', e1, e2) when x = x' ->
      Let (x, replace_at_path p new_expr e1, e2)
  | LetR (x, p), Let (x', e1, e2) when x = x' ->
      Let (x, e1, replace_at_path p new_expr e2)
  | IfCond p, If (e1, e2, e3) -> If (replace_at_path p new_expr e1, e2, e3)
  | IfThen p, If (e1, e2, e3) -> If (e1, replace_at_path p new_expr e2, e3)
  | IfElse p, If (e1, e2, e3) -> If (e1, e2, replace_at_path p new_expr e3)
  | Prim1Path (op, p), Prim1 (op', e) when op = op' ->
      Prim1 (op, replace_at_path p new_expr e)
  | Prim2L (op, p), Prim2 (op', e1, e2) when op = op' ->
      Prim2 (op, replace_at_path p new_expr e1, e2)
  | Prim2R (op, p), Prim2 (op', e1, e2) when op = op' ->
      Prim2 (op, e1, replace_at_path p new_expr e2)
  | _ -> expr

let eliminate_common_subexpressions (prog : program) : program =
  (* Find all subexpressions and their paths *)
  let rec find_subexprs path expr =
    let here = [ (expr, path) ] in
    match expr with
    | Num _ | Var _ | True | False | Nil ->
        [] (* Don't count simple expressions *)
    | Prim0 Newline | Prim0 ReadNum | Prim1 (Print, _) ->
        [] (* Skip IO operations *)
    | Prim1 (p, e) -> here @ find_subexprs (Prim1Path (p, path)) e
    | Prim2 (p, e1, e2) ->
        here
        @ find_subexprs (Prim2L (p, path)) e1
        @ find_subexprs (Prim2R (p, path)) e2
    | Let (x, e1, e2) ->
        here
        @ find_subexprs (LetL (x, path)) e1
        @ find_subexprs (LetR (x, path)) e2
    | If (e1, e2, e3) ->
        here
        @ find_subexprs (IfCond path) e1
        @ find_subexprs (IfThen path) e2
        @ find_subexprs (IfElse path) e3
    | Do exprs ->
        here
        @ List.concat
            (List.mapi (fun i e -> find_subexprs (DoPath (i, path)) e) exprs)
    | Call (f, args) ->
        here
        @ List.concat
            (List.mapi (fun i e -> find_subexprs (CallArg (f, i, path)) e) args)
  in

  (* Find duplicate expressions *)
  let find_duplicates subexprs =
    let rec group acc = function
      | [] -> acc
      | (e, p) :: rest ->
          let matches, others =
            List.partition (fun (e', _) -> expr_equal e e') rest
          in
          if matches = [] then group acc rest
          else group ((e, p :: List.map snd matches) :: acc) others
    in
    List.filter
      (fun (_, (paths : path list)) -> List.length paths > 1)
      (group [] subexprs)
  in

  (* Process an expression for CSE *)
  let process_expr expr =
    let subexprs = find_subexprs Root expr in
    let duplicates = find_duplicates subexprs in

    (* Sort duplicates by path depth to handle nested expressions correctly *)
    let sorted_dups =
      List.sort
        (fun (_, (paths1 : path list)) (_, paths2) ->
          compare (List.length paths2) (List.length paths1))
        duplicates
    in

    (* Replace duplicates with let bindings *)
    List.fold_left
      (fun acc_expr (dup_expr, paths) ->
        let var_name = gensym "cse" in
        (* Replace all occurrences with the variable *)
        let with_var =
          List.fold_left
            (fun acc path -> replace_at_path path (Var var_name) acc)
            acc_expr paths
        in
        (* Add let binding *)
        Let (var_name, dup_expr, with_var))
      expr sorted_dups
  in

  (* Process the whole program *)
  {
    defns =
      List.map
        (fun (defn : defn) -> { defn with body = process_expr defn.body })
        prog.defns;
    body = process_expr prog.body;
  }

let all_passes : (string * (program -> program)) list =
  [
    ("propagate-constants", propagate_constants);
    ("uniquify-variables", uniquify_variables);
    ("inline", inline);
    ("eliminate-common-subexpressions", eliminate_common_subexpressions);
  ]

exception InvalidPasses

let rec validate_passes : string list -> unit =
 fun passes ->
  match passes with
  | [] -> ()
  | "uniquify-variables" :: _ -> ()
  | "inline" :: _ -> raise InvalidPasses
  | "eliminate-common-subexpressions" :: _ -> raise InvalidPasses
  | _ :: l -> validate_passes l

let get_passes : string list option -> (program -> program) list =
 fun pass_spec ->
  match pass_spec with
  | None -> List.map snd all_passes
  | Some l ->
      validate_passes l;
      List.map (fun s -> List.assoc s all_passes) l

let optimize : program -> string list option -> program =
 fun prog pass_spec ->
  let passes = get_passes pass_spec in
  List.fold_left (fun p f -> f p) prog passes
