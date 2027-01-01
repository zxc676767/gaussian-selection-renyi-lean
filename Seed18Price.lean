import Seed18Mass
import MaxFaceBox

/-! The calibrated prices on the binary face have a strict gap. -/
noncomputable section
open Real MeasureTheory
namespace Selection

theorem seed18_active0 : 0 < seed18P 0 := by norm_num [seed18P]
theorem seed18_active1 : 0 < seed18P 1 := by norm_num [seed18P]

theorem seed18_prices :
    ∃ (r : Fin 3 → Fin 3) (c : Fin 3 → ℝ), Active seed18P r ∧
      c 1 < c 0 ∧ gaussianWidth seed18P = gaussianFaceCost r seed18P c := by
  obtain ⟨r,hr⟩ := active_exists seed18_law
  obtain ⟨hi,hz,ht⟩ := canonical_scores 3
  obtain ⟨c,hc⟩ := face_minimum hi hz seed18_law hr
  have hm := minimizing_mass hi (fun i => measurable_pi_apply i) ht hr c hc
  have he := calibrated_gaussianJ hm
  refine ⟨r,c,hr,?_,maxFaceOpt.attain seed18_law hr hc⟩
  apply (gaussianJ_strictMono seed18_law c).lt_iff_lt.mp
  rw [←he 1 seed18_active1,←he 0 seed18_active0]
  norm_num [seed18P]

def seed18Shift (c : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :=
  if i = 2 then c 1 - t else c i

theorem seed18_shift_price (u t : ℝ) (c : Fin 3 → ℝ) :
    ∑ i, seed18Q u i * seed18Shift c t i =
       (∑ i, seed18P i * c i) + (u/8*(c 0-c 1)-t)*exp (-u) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change (2/3+(u/8)*exp (-u))*c 0 + (1/3-(u/8+1)*exp (-u))*c 1 +
    exp (-u)*(c 1-t) = (2/3*c 0 + 1/3*c 1 + 0*c 2) + _
  ring

end Selection
