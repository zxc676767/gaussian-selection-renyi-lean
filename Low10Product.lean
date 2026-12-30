import Low10Slope
import NearMoments

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ}

def low10P (p v : Fin n → ℝ) (i : Fin n) (x t : ℝ) :=
  (∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t-(x+v j))) / gaussianJ p v (-x)

theorem low10_density {v : Fin n → ℝ} {i : Fin n} (hi : 0 < p i) (hv : v i = 0)
    (x : ℝ) : osc9Density x (low10P p v i x) = nearDensity p v x := by
  ext t
  rw [osc9Density,low10P,nearDensity,gaussianK,← Finset.mul_prod_erase _ _ (mem_positiveSupport.mpr hi),hv,sub_zero]
  simp only [sub_add_eq_sub_sub]
  ring

theorem low10_bend (hp : Law p) {v : Fin n → ℝ} (hv : ∀ j, 0 < p j → v j ≤ 0)
    (i : Fin n) (x : ℝ) : Cap10Bend x (low10P p v i x) := by
  let S := (positiveSupport p).erase i
  have hl (t : ℝ) : log (low10P p v i x t) =
      (∑ j ∈ S, osc9Z (x+v j) t) - log (gaussianJ p v (-x)) := by
    rw [low10P,log_div (Finset.prod_pos (fun _ _ => gaussianPhi_pos _)).ne'
      (gaussianJ_pos hp v _).ne',log_prod _ _ (fun _ _ => (gaussianPhi_pos _).ne')]
    rfl
  intro a b c hab hbc _
  simp only [hl,sub_sub_sub_cancel_right,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  exact low10_factor (le_of_eq_of_le rfl (add_le_of_nonpos_right
    (hv j (mem_positiveSupport.mp (Finset.mem_of_mem_erase hj))))) hab hbc

theorem low10_law (hp : Law p) {v : Fin n → ℝ} (hv : ∀ j, 0 < p j → v j ≤ 0)
    {i : Fin n} (hi : 0 < p i) (he : v i = 0) {x : ℝ} (hx : 0 ≤ x)
    (hm : gaussianM p v x ≤ 5) : Cap10Law x (low10P p v i x) := by
  refine ⟨hx,?_,?_,low10_bend hp hv _ _,?_,?_⟩
  · intro a b hab
    exact div_le_div_of_nonneg_right (Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
      (fun _ _ => gaussianPhi_strict.monotone (sub_le_sub_right hab _))) (gaussianJ_pos hp v _).le
  · intro t
    exact (div_pos (Finset.prod_pos (fun _ _ => gaussianPhi_pos _)) (gaussianJ_pos hp v _)).le
  · rw [low10_density hi he,(near_mass hp v x).2]
  rw [cap10M,cap10Int,low10_density hi he,(near_first hp v x).2]
  exact hm

end Selection
