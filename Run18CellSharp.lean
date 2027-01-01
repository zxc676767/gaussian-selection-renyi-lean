import Run18CellCover

/-! Exact range of constant cutoffs obtained from these cells alone.
This is a limitation on the cell cover, not a sign obstruction. -/
noncomputable section
open Set
namespace Selection

variable {x y A B : ℝ}

theorem Cell18Cover.bounds (hc : Cell18Cover x y) :
    x ∈ Icc (-1/192:ℝ) (371/192) ∧ y ∈ Icc (-1/192:ℝ) (771/192) ∧ x+y ≤ 129/32 := by
  obtain ⟨a,b,⟨ha,hb,hs⟩,hu,hv⟩ := hc
  have h1 : (a:ℝ) ≤ 92 := by exact_mod_cast ha
  have h2 : (b:ℝ) ≤ 192 := by exact_mod_cast hb
  have h3 : (a:ℝ)+b ≤ 192 := by exact_mod_cast hs
  obtain ⟨h4,h5⟩ := cell18_delta.mp hu
  obtain ⟨h6,h7⟩ := cell18_delta.mp hv
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;>
    linarith only [h1,h2,h3,h4,h5,h6,h7,Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]

theorem cell18_miss (hx : 3/192 < x) (hy : 767/192 < y) : ¬ Cell18Cover x y := by
  rintro ⟨a,b,⟨_,_,h⟩,h1,h2⟩
  have ha : (0:ℝ) < a := by linarith only [hx,(cell18_delta.mp h1).1]
  have hb : (191:ℝ) < b := by linarith only [hy,(cell18_delta.mp h2).1]
  have ha' : 0 < a := by exact_mod_cast ha
  have hb' : 191 < b := by exact_mod_cast hb
  omega

theorem cell18_optimal (ha : 3/192 < A) (hb : 2 ≤ B) :
    (∀ x y : ℝ, 0 < x → 0 < y → x ≤ A → x+y ≤ B → Cell18Cover x y) ↔
      A ≤ 371/192 ∧ B ≤ 385/96 := by
  constructor
  · intro hf
    constructor
    · by_contra! h
      let e := min (A-371/192) (1/32)
      have he : 0 < e := lt_min (sub_pos.mpr h) (by norm_num)
      have h1 : e ≤ A-371/192 := min_le_left _ _
      have h2 : e ≤ 1/32 := min_le_right _ _
      have hc := hf (371/192+e) e (by positivity) he (by linarith only [h1])
        (by linarith only [h2,hb])
      linarith only [he,hc.bounds.1.2]
    by_contra! h
    let e := min (A-3/192) ((B-385/96)/2)
    have he : 0 < e := lt_min (sub_pos.mpr ha) (by linarith only [h])
    have h1 : e ≤ A-3/192 := min_le_left _ _
    have h2 : e ≤ (B-385/96)/2 := min_le_right _ _
    exact cell18_miss (lt_add_of_pos_right _ he) (lt_add_of_pos_right _ he)
      (hf _ _ (by positivity) (by positivity) (by linarith only [h1]) (by linarith only [h2]))
  rintro ⟨h1,h2⟩ x y hx hy hx' hs
  exact cell18_triangle ⟨hx.le,hx'.trans h1⟩ hy.le (hs.trans h2)

end Selection
