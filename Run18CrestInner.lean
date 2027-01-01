import Run18CrestJoint

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_inner {x : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hx : u < x) (hy : x < v) (hl : crest18I d u ≤ 0) (hr : crest18I d v ≤ 0) :
    crest18I d x < 0 := by
  have h := hx.trans hy
  let a := (v-x)/(v-u)
  let b := (x-u)/(v-u)
  have ha : 0 < a := div_pos (sub_pos.mpr hy) (sub_pos.mpr h)
  have hb : 0 < b := div_pos (sub_pos.mpr hx) (sub_pos.mpr h)
  have hs : a+b = 1 := by
    rw [show a+b = (v-x+(x-u))/(v-u) from (add_div _ _ _).symm,
      show v-x+(x-u) = v-u by ring,div_self (sub_pos.mpr h).ne']
  have he : a*u+b*v = x := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff (sub_pos.mpr h).ne']
    ring
  have ht := crest18_joint ha hb hs hd hd hu (hu.trans h.le) (Or.inr h.ne)
  rw [←add_mul,hs,one_mul,he] at ht
  exact ht.trans_le (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hl)
    (mul_nonpos_of_nonneg_of_nonpos hb.le hr))

end Selection
