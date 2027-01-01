import Run18DaggerUnique
import Run18FloorObstacle

noncomputable section
open Real
namespace Selection

theorem dagger18_obstruction {b S x : ℝ} (hb : 0 < b) (hs : 0 < S) (hx : 0 < x)
    (h1 : b*S*x-b*x^2/2 ≤ log (1+b*S*x))
    (h2 : S ≤ x → b*((S^2+(x-S)^2)/2) ≤ log (1+b*S*x)) :
    b*S^2 ≤ dagger18Z := by
  by_contra! hz
  have hp := dagger18_point
  rcases le_total x S with hl|hl
  · have hm := hp.bounds.1.trans hz
    exact (floor18_obstacle (c := 0) hm (by norm_num)
      (by rw [zero_mul];exact (floor18_positive hm).le) hb hs hx
      (by simpa using hl) le_rfl).not_le h1
  have hv : 1 ≤ x/S := (le_div_iff₀ hs).mpr (by simpa using hl)
  have ht := hp.tangent (zero_le_one.trans hv)
  have hz' : 0 < dagger18Z := lt_trans (by norm_num : (0:ℝ)<2) hp.high
  have he : 0 < dagger18M (b*S^2) (x/S) :=
    (le_trans (by positivity) ht).trans_lt
      (dagger18_mono hp.high hz hv)
  rw [dagger18M,show b*S^2*(x/S) = b*S*x by field_simp; ring,
    show b*S^2*(1+(x/S-1)^2)/2 = b*((S^2+(x-S)^2)/2) by
      field_simp
      ring] at he
  exact he.not_le (sub_nonpos.mpr (h2 hl))

end Selection
