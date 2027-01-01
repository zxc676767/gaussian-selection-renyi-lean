import Run18GroupCompare
import Run18GroupProfile
import Run18BarrierChoice
import Orbit12Mix

/-! Remove the two Gaussian profile terms at a cost independent
of the masses. The free truncation level lies below the tail scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem group18_clip {k : ℝ} (hk : 1 ≤ k) :
    clip10U (barrier18Z k) ≤ barrier18C/k := by
  rw [clip10U,barrier18_pdf,barrier18_z_pdf hk,mul_one_div]
  exact sub_le_self _ (mul_nonneg (barrier18_z_pos _) (gaussianPhi_pos _).le)

variable {n : ℕ} [NeZero n] {p q u : Fin n → ℝ} {b x y t : ℝ}

theorem group18_remove (hn : 2 < n) (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (hu : Law u) (ht : TwoMass u 1 (n-1) x y)
    (hw : gaussianWidth u ≤ gaussianWidth (mix18P b p q))
    (hz : 0 ≤ t) (hl : t ≤ value18L (barrier18K (n-1))) :
    (b-x)*(value18L (barrier18K (n-1))-t) ≤
      bin18Lambda*(b*mix18H p) + group18Error (barrier18K (n-1)) + clip10U t := by
  rcases le_total x b with hx|hx
  · have he := group18_difference hb (value18_shape (by omega) hu ht).1 hz
    rw [abs_of_nonneg (sub_nonneg.mpr hx)] at he
    linarith only [group18_entropy hn hp hq hd hb hu ht hw,he]
  have hh := (orbit12_nonneg hp).trans (mix18_linear hp)
  have hm : 0 ≤ bin18Lambda*(b*mix18H p) := by
    rw [mul_left_comm]
    exact mul_nonneg hb.1.le hh
  have hE : 0 ≤ group18Error (barrier18K (n-1)) := by
    have hk := barrier18_K_pos (by omega : 1 < n-1)
    have hc := value18_constant
    unfold group18Error
    positivity
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hl)).trans
    (add_nonneg (add_nonneg hm hE) (group18_nonneg t))

end Selection
