import Triad11Weight
import CurvatureUpper
import CurvatureLower

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ε : ℝ} {n : ℕ} {u c : Fin n → ℝ} {α t y m : ℝ}

theorem triad11_M_cap (hy : y ≤ 16/5) : gaussianM (nearUniform 3) 0 y ≤ 44 := by
  have hp := nearUniform_law (by decide : 0 < 3)
  let M := gaussianM (nearUniform 3) 0
  have h0 : M 0 ≤ 39 := by
    have hB := (le_abs_self _).trans (sharp10_bigB (y := 0) (by norm_num)).1
    change gaussianM (nearUniform 3) 0 0 ≤ 39
    rw [gaussianM,neg_zero]
    change sharp10B 0 / sharp9P 0 ≤ _
    rw [sharp9_P0]
    linarith only [hB]
  rcases le_or_gt y 0 with he|he
  · have hm : StrictMono M := strictMono_of_deriv_pos (gaussianM_deriv_pos hp 0)
    exact (hm.monotone he).trans (h0.trans (by norm_num))
  have hd (z) : HasDerivAt M (deriv M z) z := ((gaussianM_smooth hp 0).1 z).hasDerivAt
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope M (deriv M) he
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hu : deriv M z < 1 := gaussianM_deriv_lt_one hp 0 _
  rw [hz,sub_zero,div_lt_iff₀ he] at hu
  change M y ≤ _
  linarith only [hu,h0,hy]

theorem triad11_pressure (hm : Sharp10Matched) (hε : ε ∈ Ioc (0:ℝ) (1/10^5)) (hα : triadOrder-(ε/100) ≤ α)
    (hp : Law u) (ht : t ∈ Ioo (-32/15:ℝ) (32/15)) (hy : -t < y) (hu : y ≤ 16/5)
    (he : gaussianM (nearUniform 3) 0 y = gaussianM u c (-(m+t)))
    (hd : deriv (gaussianM u c) (-(m+t)) ≤ deriv (gaussianM (nearUniform 3) 0) y) :
    triad11WeightD ε t / triad11Weight ε t < sharp9H u c (α-1) (-(m+t)) := by
  have h0 := triad11_margin hm (show -t ∈ Ioo (-32/15:ℝ) (32/15)
    from ⟨by linarith only [ht.2],by linarith only [ht.1]⟩) hy
  rw [neg_sq] at h0
  have hW := triad11_weight_ratio hε (Ioo_subset_Icc_self ht)
  have hM := gaussianM_pos hp c (-(m+t))
  have hM' := he.symm.trans_le (triad11_M_cap hu)
  have hD := div_le_div_of_nonneg_right hd hM.le
  have hB : (triadOrder-1)*gaussianM u c (-(m+t)) ≤
      (α-1)*gaussianM u c (-(m+t))+44*(ε/100) := by
    have hb : 0 < (ε/100) := by exact div_pos hε.1 (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hα hM.le,mul_le_mul_of_nonneg_right hM' hb.le]
  unfold sharp9H at h0 ⊢
  rw [he] at h0
  have hh : 44*(ε/100) < ε/2 := by
    linarith only [hε.1]
  linarith only [hW,h0,hB,hD,hh]

end Selection
