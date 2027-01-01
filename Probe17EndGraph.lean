import Diagonal17Conclusion
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0

private def pad17 (n w : Nat) : String :=
  let st := toString n
  String.mk (List.replicate (w-st.length) '0') ++ st

private def route17 (root : Name) (expected : Array String) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let (_, result) := ((CollectAxioms.collect root).run env).run {}
  for ax in result.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in {root}"
  for label in expected do
    unless result.visited.contains (.str `Selection label) do
      throwError "missing dependency {label} of {root}"
  logInfo m!"{root} | checked {expected.size} required dependencies | axioms {result.axioms}"

private def row17Names (family : String) (i : Nat) : Array String := Id.run do
  let row := pad17 i 3
  let mut acc := #[family ++ "_pass_" ++ row]
  for k in [:36] do
    acc := acc.push (family ++ "_block_" ++ row ++ "_" ++ pad17 k 2)
  return acc

private def sample17Names (w : Bool) (i : Nat) : Array String := Id.run do
  let row := (if w then "w" else "") ++ pad17 i 4
  let mut acc := #["fx17_pass_" ++ row]
  for k in [:8] do
    acc := acc.push ("fx17_sub_" ++ row ++ "_" ++ toString k)
  return acc

private def vector17Names (family : String) (i : Nat) : Array String := Id.run do
  let row := "bind17_" ++ family ++ "_" ++ pad17 i 3
  let mut acc := #[row]
  for k in [:4] do
    acc := acc.push (row ++ "_part" ++ toString k)
  return acc

run_cmd
  let mut must := #["grid17_rows","word17_rows","fx17_rounding","bind17_all","bind17_table_rows",
    "bind17_weight_rows","bind17_group","diagonal17_rounding"]
  for i in [:115] do
    must := must ++ row17Names "grid17" i ++ row17Names "word17" i
  for i in [:28] do
    must := must ++ sample17Names true i
  for i in [:2592] do
    if i % 4 != 0 then
      must := must ++ sample17Names false i
  for item in #[("x",115),("nx",115),("nz",238),("z",238),("y",215),("ny",215)] do
    for i in [:item.2] do
      must := must ++ vector17Names item.1 i
  must := must ++ #["bind18_span_00","bind18_span_01","bind18_span_02","bind18_span_03","bind18_span_04","bind18_span_05","bind18_span_06","bind18_span_07","bind18_span_08","bind18_span_09"]
  unless must.size == 31956 do throwError "unexpected size {must.size}"
  route17 ``Selection.diagonal17_endpoints
    (must ++ #["diagonal17_positive","d17_interval","d17_triangle","d17_analytic","diag17_positive"])
  route17 ``Selection.PriceSolution.diagonal17_exclude
    (must ++ #["d17_check","d17_triangle","d17_analytic","diag17_positive"])

