import Run18RecoverTailBase
import Run18GroupTangent

/-! Power sums on a fixed conditional ray are strictly decreasing
before the half-mass endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

def recovertail18W (a w x : ℝ) := (1-x)^a+w*x^a

theorem recovertail18_power (hq : Law q) (a : ℝ) (hx : 0 ≤ x) :
    ∑ i, (recovertail18P q x i)^a = recovertail18W a (∑ k, q k ^ a) x := by
  rw [Fin.sum_univ_succ,recovertail18_zero,recovertail18W,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [recovertail18_succ,mul_rpow hx (hq.1 k),mul_comm]

theorem recovertail18_strict (ha : 1 < a) (hw : w ∈ Icc (0:ℝ) 1) :
    StrictAntiOn (recovertail18W a w) (Ioo 0 (1/2)) := by
  intro x hx y hy hxy
  have hp := zero_lt_one.trans ha
  have hy' : y < 1-y := by linarith only [hy.2]
  have h := group18_tangent (show 0 ≤ 1-x by linarith only [hx.2]) (hy.1.trans hy') ha
  have k := mul_le_mul_of_nonneg_left (group18_tangent hx.1.le hy.1 ha) hw.1
  have hgap : w*y^(a-1) < (1-y)^(a-1) :=
    (mul_le_of_le_one_left (rpow_nonneg hy.1.le _) hw.2).trans_lt
      (rpow_lt_rpow hy.1.le hy' (sub_pos.mpr ha))
  have hd := mul_pos (mul_pos hp (sub_pos.mpr hgap)) (sub_pos.mpr hxy)
  unfold recovertail18W
  linarith only [h,k,hd]

end Selection
