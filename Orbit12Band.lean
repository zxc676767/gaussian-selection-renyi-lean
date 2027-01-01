import Orbit12Length

/-! The prefix and suffix envelopes yield a length test even in case
of tangency, without a decomposition into monotonicity intervals. -/
noncomputable section
open Real Set
namespace Selection

def Orbit12Rel (strict : Bool) (a b : ℝ) := if strict then a < b else a ≤ b

theorem Orbit12Rel.right {strict : Bool} {a b c : ℝ}
    (h : Orbit12Rel strict a b) (h' : b ≤ c) : Orbit12Rel strict a c := by
  cases strict
  · exact (show a ≤ b from h).trans h'
  exact (show a < b from h).trans_le h'

theorem Orbit12Rel.left {strict : Bool} {a b c : ℝ}
    (h : Orbit12Rel strict b c) (h' : a ≤ b) : Orbit12Rel strict a c := by
  cases strict
  · exact h'.trans h
  exact h'.trans_lt h

def orbit12Band (strict : Bool) (f : ℝ → ℝ) (W α : ℝ) :=
  orbit12Length {u ∈ Ioo 0 W |
    Orbit12Rel strict α (orbit12Peak f 0 u) ∧
    Orbit12Rel strict (-(orbit12Peak (-f) u W)) α}

theorem orbit12_band (strict : Bool) (f : ℝ → ℝ) (W α : ℝ)
    (hf : ContinuousOn f (Icc 0 W)) (hb : ∀ x ∈ Icc 0 W, f x ∈ Icc (-2) 2) :
    0 < orbit12Band strict f W α ↔ ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ W ∧
      Orbit12Rel strict α (f x) ∧ Orbit12Rel strict (f y) α := by
  let S := {u ∈ Ioo 0 W | ∃ x y, x ∈ Icc 0 u ∧ y ∈ Icc u W ∧
    Orbit12Rel strict α (f x) ∧ Orbit12Rel strict (f y) α}
  have he : {u ∈ Ioo 0 W |
      Orbit12Rel strict α (orbit12Peak f 0 u) ∧
      Orbit12Rel strict (-(orbit12Peak (-f) u W)) α} = S := by
    ext u
    by_cases hu : u ∈ Ioo 0 W
    · have hl : Icc 0 u ⊆ Icc 0 W := Icc_subset_Icc_right hu.2.le
      have hr : Icc u W ⊆ Icc 0 W := Icc_subset_Icc_left hu.1.le
      obtain ⟨x,hx,hxp,hxl⟩ := orbit12_peak hu.1 (hf.mono hl) (fun t ht => hb t (hl ht))
      have hn (t) (ht : t ∈ Icc u W) : (-f) t ∈ Icc (-2:ℝ) 2 := by
        have hh := hb t (hr ht)
        rw [Pi.neg_apply]
        exact ⟨neg_le_neg hh.2,by linarith only [hh.1]⟩
      obtain ⟨y,hy,hyp,hyr⟩ := orbit12_peak hu.2 (hf.neg.mono hr) hn
      change orbit12Peak (-f) u W = -(f y) at hyp
      simp only [mem_setOf_eq,hxp,hyp,neg_neg]
      constructor
      · rintro ⟨_,h1,h2⟩
        exact ⟨hu,x,y,hx,hy,h1,h2⟩
      rintro ⟨_,p,q,hp,hq,h1,h2⟩
      exact ⟨hu,h1.right (hxl p hp),h2.left (neg_le_neg_iff.mp (hyr q hq))⟩
    simp only [S,mem_setOf_eq,hu,false_and]
  have hc : S.OrdConnected := by
    constructor
    rintro u ⟨hu,x,_,hx,_,h1,_⟩ v ⟨hv,_,y,_,hy,_,h2⟩ t ht
    exact ⟨⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩,x,y,
      ⟨hx.1,hx.2.trans ht.1⟩,⟨ht.2.trans hy.1,hy.2⟩,h1,h2⟩
  rw [orbit12Band,he,orbit12_positive_span hc (show S ⊆ Ioo 0 W from fun _ h => h.1)]
  constructor
  · rintro ⟨u,⟨_,x,_,hx,_,h1,_⟩,v,⟨_,_,y,_,hy,_,h2⟩,huv⟩
    exact ⟨x,y,hx.1,(hx.2.trans_lt huv).trans_le hy.1,hy.2,h1,h2⟩
  rintro ⟨x,y,hx,hxy,hy,h1,h2⟩
  have hs (u) (hu : x < u) (hu' : u < y) : u ∈ S :=
    ⟨⟨hx.trans_lt hu,hu'.trans_le hy⟩,x,y,⟨hx,hu.le⟩,⟨hu'.le,hy⟩,h1,h2⟩
  obtain ⟨u,hu,hu'⟩ := exists_between hxy
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  exact ⟨u,hs u hu hu',v,hs v (hu.trans hv) hv',hv⟩

end Selection
