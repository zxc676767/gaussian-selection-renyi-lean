import Triad11Box
import Triad11Compact

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
theorem triad11_core_box {J : ℝ → ℝ} {a : ℝ}
    (hq : Cert8In (cert8Bracket 76972 76990 100000) (triad11Q J a))
    (hr : Cert8In (cert8Bracket 36396 36413 100000) (triad11R J a))
    (hs : Cert8In (cert8Bracket (-720) (-650) 100000) (triad11U J a))
    (ht : Cert8In (cert8Bracket (-13600) (-10250) 100000) (triad11V J a)) :
    Triad11Four J a := by
  have hβ := cert8_box_zero
  have A := (((sharp10_two.mul hq).sub sharp10_one).mul hq).sub hr
  have B := (((sharp10_three.mul hq).sub sharp10_two).mul hr).sub hs
  have C := (((sharp10_four.mul hq).sub sharp10_three).mul hs).sub ht
  have D := ((sharp10_three.mul hβ).sub sharp10_one).add hq
  have E := ((sharp10_four.mul hβ).sub sharp10_one).add hq
  have F := ((sharp10_three.mul hβ).sub sharp10_three).add (triad11_six.mul hq)
  have p := (((((sharp10_two.mul (hβ.pow 2)).sub ((sharp10_three.mul hβ).mul
    (sharp10_one.sub hq))).add sharp10_one).sub (sharp10_three.mul hq)).add
    (sharp10_three.mul (hq.pow 2))).sub hr
  have w := ((D.mul p).add (F.mul A)).sub B
  have g := (((((E.mul w).add (A.mul p)).add (D.mul ((F.mul A).sub B))).add
    (triad11_six.mul (A.pow 2))).add
    (F.mul ((((sharp10_four.mul hq).sub sharp10_one).mul A).sub B))).sub
    ((((sharp10_three.mul A).mul hr).add (((sharp10_three.mul hq).sub sharp10_two).mul B)).sub C)
  have l := sharp10_one.sub hq
  have hD := cert8_box_zero.sub w
  rw [zero_sub] at hD
  have n8 : Cert8In (cert8BoxConst 8) 8 := by simpa using cert8_box_const 8
  have n10 : Cert8In (cert8BoxConst 10) 10 := by simpa using cert8_box_const 10
  have n11 : Cert8In (cert8BoxConst 11) 11 := by simpa using cert8_box_const 11
  have n23 : Cert8In (cert8BoxConst 23) 23 := by simpa using cert8_box_const 23
  have n28 : Cert8In (cert8BoxConst 28) 28 := by simpa using cert8_box_const 28
  have n56 : Cert8In (cert8BoxConst 56) 56 := by simpa using cert8_box_const 56
  have b1 := (n8.mul p).sub ((sharp10_three.mul l).pow 2)
  have b2 := ((sharp10_four.mul (sharp10_two.add l)).mul (p.sub hD)).sub
    ((((triad11_six.mul p).sub (sharp10_three.mul l)).sub (triad11_six.mul (l.pow 2))).pow 2)
  have b3 := ((sharp10_two.add l).add (n23.mul p)).sub (n56.mul (l.pow 2))
  have H := (((n11.mul p).sub (sharp10_three.mul l)).sub (n8.mul hD)).sub
    ((n10.sub (n28.mul l)).mul (l.pow 2))
  have b4 := ((sharp10_four.mul b3).mul ((p.sub (sharp10_two.mul hD)).add g)).sub (H.pow 2)
  exact ⟨sub_pos.mp (triad11_box_pos b1 (by decide +kernel)),
    sub_pos.mp (triad11_box_pos b2 (by decide +kernel)),
    triad11_box_pos b3 (by decide +kernel),sub_pos.mp (triad11_box_pos b4 (by decide +kernel))⟩

end Selection
