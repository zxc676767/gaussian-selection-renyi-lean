import Triad11Tight
import Sharp10Fourth

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {n : ℕ} {u v : Fin n → ℝ} {y d : ℝ}

theorem triad11_tube (hp : Law u) (hs : (positiveSupport u).card = 3)
    (hv : ∀ i, 0 < u i → v i ∈ Icc (-d) 0) (hy : y ∈ Icc (-d) 0)
    (hd : d ≤ 1) :
    let J := gaussianJ u v
    |J y-sharp9P 0| ≤ 60*d ∧
    |deriv J y-sharp10B 0| ≤ 60*d/40 ∧
    |deriv (deriv J) y-sharp10C 0| ≤ 60*d/120 ∧
    |triad11J3 J y-sharp10D 0| ≤ 60*d/30 ∧
    |triad11J4 J y-sharp10E 0| ≤ 60*d/5 ∧
    |triad11J5 J y-deriv sharp10E 0| ≤ 60*d := by
  intro J
  unfold J sharp10E sharp10D sharp10C sharp10B
  rw [← triad11_center hs]
  have h0 := triad11_growth0.move hp hs hv hy hd
    (maxLoss_integrable hp v y) (maxLoss_integrable hp 0 0)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [gaussianJ_loss hp,gaussianJ_loss hp 0]
    exact h0
  · have hd' (w : Fin n → ℝ) := mixtureLoss_first (supportMax_meas hp w)
      (supportMax_integrable hp w) (maxLoss_integrable hp w) gaussianOmega_affine_bound
    have hh := triad11_scaled_move (b := 40) (by norm_num) triad11_scaled1 hp hs hv hy hd (hd' v y).1 (hd' 0 0).1
    rw [gaussianJ_loss hp,gaussianJ_loss hp 0,(hd' v y).2.deriv,(hd' 0 0).2.deriv]
    exact hh
  · have hd' (w : Fin n → ℝ) := mixtureLoss_second (supportMax_meas hp w)
      (supportMax_integrable hp w) (maxLoss_integrable hp w) gaussianOmega_affine_bound
    have hh := triad11_scaled_move (b := 120) (by norm_num) triad11_scaled2 hp hs hv hy hd (hd' v y).1 (hd' 0 0).1
    rw [gaussianJ_loss hp,gaussianJ_loss hp 0,(hd' v y).2.deriv,(hd' 0 0).2.deriv]
    exact hh
  · have hd' (w : Fin n → ℝ) := mixtureLoss_third (supportMax_meas hp w)
      (supportMax_integrable hp w) (maxLoss_integrable hp w) gaussianOmega_affine_bound
    have hh := triad11_scaled_move (b := 30) (by norm_num) triad11_scaled3 hp hs hv hy hd (hd' v y).1 (hd' 0 0).1
    unfold triad11J3
    rw [gaussianJ_loss hp,gaussianJ_loss hp 0,(hd' v y).2.deriv,(hd' 0 0).2.deriv]
    exact hh
  · have hh := triad11_scaled_move (b := 5) (by norm_num) triad11_scaled4 hp hs hv hy hd (triad11_fourth hp v y).1
      (triad11_fourth hp 0 0).1
    change |deriv (triad11J3 (gaussianJ u v)) y-deriv (triad11J3 (gaussianJ u 0)) 0| ≤ _
    rw [(triad11_fourth hp v y).2.deriv,(triad11_fourth hp 0 0).2.deriv]
    exact hh
  have hh := triad11_growth5.move hp hs hv hy hd (triad11_fifth hp v y).1
    (triad11_fifth hp 0 0).1
  change |deriv (triad11J4 (gaussianJ u v)) y-deriv (triad11J4 (gaussianJ u 0)) 0| ≤ _
  rw [(triad11_fifth hp v y).2.deriv,(triad11_fifth hp 0 0).2.deriv]
  exact hh

end Selection
