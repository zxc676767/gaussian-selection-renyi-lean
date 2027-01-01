import Sample18Real
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0

/- A reachability test independent of the list of #print commands.
   Check all row and block proofs under the real-valued conclusion. -/
run_cmd
  let env ← getEnv
  let goal := ``Selection.sample18_real
  let (_, out) := ((CollectAxioms.collect goal).run env).run {}
  let mut n := 0
  for j in [0:1664] do
    if j % 4 != 0 then
      let row := ((toString j).toList.reverse ++ ['0','0','0']).take 4
      let tag := String.mk row.reverse
      let key := ("Selection.fx17_pass_" ++ tag).toName
      unless out.visited.contains key do throwError "missing {key}"
      for i in [0:8] do
        let k := ("Selection.fx17_sub_" ++ tag ++ "_" ++ toString i).toName
        unless out.visited.contains k do throwError "missing {k}"
      n := n + 1
  unless n == 1248 do throwError "wrong row count {n}"
  let support := [``Selection.sample18_signed, ``Selection.sample18_left,
    ``Selection.sample18_prefix, ``Selection.bind17_group, ``Selection.fx17_sample,
    ``Selection.fx17_eight, ``Selection.fold17_tail, ``Selection.fold17_complement,
    ``Selection.fx17_phi, ``Selection.rat17_cdf, ``Selection.rat17_cast_p]
  for key in support do
    unless out.visited.contains key do throwError "missing {key}"
  logInfo m!"{goal} | rows {n} | blocks {8*n} | support {support.length} | axioms {out.axioms}"
