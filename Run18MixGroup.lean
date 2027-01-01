import Run18MixMajor
import Run18MixLaw
import Run18MixJoint

/-! Two disjoint groups on a common finite alphabet. The labels need
not be ordered by group. Both laws may contain zeros. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {b : ℝ}

theorem mix18_below {r : Fin n → Fin n} (hr : Active p r) (a x : Fin n → ℝ)
    {i : Fin n} (hi : 0 < p i) : x i + a i ≤ mix18Top r a x := by
  have h := le_topValue (fun j => x (r j) + a (r j)) i
  rw [hr.2 _ hi] at h
  exact h

set_option maxHeartbeats 900000 in
theorem mix18_group (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1) :
    gaussianWidth (mix18P b p q) ≤
      b * gaussianWidth p + (1-b) * gaussianWidth q + √2 * bin18G b := by
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨s,hs⟩ := active_exists hq
  obtain ⟨a,ha⟩ := mix18_price hp hr
  obtain ⟨c,hc⟩ := mix18_price hq hs
  obtain ⟨t,ht⟩ := mix18_independent (mix18_meas r a) (mix18_meas s c)
    (mix18_disjoint hr hs hd a c) (mix18_center r a).1 (mix18_center s c).1
    (mix18_center s c).2 (mix18_order hp hr a) (mix18_order hq hs c) hb
  let d := fun i => if 0 < p i then a i - (mix18Mean r a + t) else c i - mix18Mean s c
  have h1 (i) (hi : 0 < p i) : d i = a i - (mix18Mean r a + t) := if_pos hi
  have h2 (i) (hi : 0 < q i) : d i = c i - mix18Mean s c :=
    if_neg (not_lt.mpr (mix18_other hp hd.symm hi).le)
  have hu := mix18_law hp hq (Ioo_subset_Icc_self hb)
  have hm : gaussianWidth (mix18P b p q) ≤
      (∫ x, max (mix18X r a x - mix18X s c x - t) 0 ∂gaussianSpace n)
        - ∑ i, mix18P b p q i*d i := by
    apply mix18_dom r s a c t hu d
    intro x i hi
    rcases (mix18_mem hp hq hb i).mp hi with h|h
    · left
      rw [h1 i h,mix18X]
      linarith only [mix18_below hr a x h]
    right
    rw [h2 i h,mix18X]
    linarith only [mix18_below hs c x h]
  rw [mix18_split,mix18_dot hp _ _ _ h1,mix18_dot hq _ _ _ h2] at hm
  rw [ha,hc]
  linarith only [hm,ht]

end Selection
