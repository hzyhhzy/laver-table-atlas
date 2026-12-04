import Lean

open Lean Elab Term

/-- Inspect a named private declaration in the pinned upstream source without
changing that source. Exact-name lookup includes the numeric name component. -/
elab "pinnedBody " mod:str " / " decl:str : term => do
  let stem := Name.num ((Name.str .anonymous "_private") ++ mod.getString.toName) 0
  let name := stem ++ decl.getString.toName
  unless (← getEnv).contains name do throwError "unknown pinned declaration {name}"
  Lean.Meta.mkConstWithFreshMVarLevels name
