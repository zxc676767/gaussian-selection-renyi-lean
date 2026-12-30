import Cert8HornerReal
import Cert8Lookup
import Cert8Global
import MillsConclusion

/-! A fixed number of integer operations suffices at each new point.
The mesh coefficients, the residual and the initial value were all
checked independently of this evaluator. -/
noncomputable section
open Set
namespace Selection

theorem cert8_omega_int {x : ℤ} (hx : |x| ≤ 23*(cert8DenX:ℤ)) :
    |gaussianOmega ((x:ℝ)/cert8DenX) - (cert8OmegaInt x:ℝ)/cert8Scale| ≤ 1/10^66 := by
  let z := cert8Part x
  let t := (z:ℝ)/cert8DenX
  let p := cert8Atlas (cert8Cell x)
  have hz : z ≤ cert8DenX := (cert8_split hx).1
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,
    (div_le_one (Nat.cast_pos.mpr cert8_den_x)).mpr (Nat.cast_le.mpr hz)⟩
  have h := cert8_global (cert8_cell_lt x) ht
  have he : (x:ℝ)/cert8DenX = cert8Site ((cert8Cell x:ℤ)-736) t := by
    rw [cert8Site]
    push_cast
    exact cert8_lookup_real hx
  rw [he]
  apply (abs_sub_le _ (cert8Approx p t) _).trans
  apply le_trans (b := (1:ℝ)/10^67+1/10^120)
  swap
  · norm_num
  apply add_le_add h
  rw [cert8Approx,← sub_div,abs_div,abs_of_pos cert8_scale_pos,div_le_iff₀ cert8_scale_pos]
  exact (cert8_h_error hz p).trans (by norm_num [cert8Scale])

theorem cert8_lipschitz_aux {x y : ℝ} (h : x ≤ y) :
    |gaussianOmega x-gaussianOmega y| ≤ |x-y| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (gaussianOmega_strictAnti.antitone h)),
    abs_of_nonpos (sub_nonpos.mpr h)]
  have hl := millsL_strict.monotone h
  unfold millsL at hl
  linarith only [hl]

theorem cert8_lipschitz (x y : ℝ) :
    |gaussianOmega x-gaussianOmega y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · exact cert8_lipschitz_aux h
  rw [abs_sub_comm,abs_sub_comm x]
  exact cert8_lipschitz_aux h

theorem cert8_omega_near {x : ℤ} (hx : |x| ≤ 23*(cert8DenX:ℤ)) (y : ℝ) :
    |gaussianOmega y - (cert8OmegaInt x:ℝ)/cert8Scale| ≤
      |y-(x:ℝ)/cert8DenX| + 1/10^66 :=
  (abs_sub_le _ (gaussianOmega ((x:ℝ)/cert8DenX)) _).trans
    (add_le_add (cert8_lipschitz _ _) (cert8_omega_int hx))

end Selection
