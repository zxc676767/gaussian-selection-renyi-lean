import Orbit11Count

/-! A missed zero forces at least one genuinely new zero at the next depth. No simplicity or sign change is assumed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {a b x : ℝ} {j : ℕ}

theorem rootstop18_growth (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : x ∈ Ioo a b) (he : F x = 0) (hn : x ∉ orbit11Hits F j a b) :
    ∃ y ∈ orbit11Hits F (j+1) a b, y ∉ orbit11Hits F j a b := by
  induction j generalizing a b with
  | zero =>
    have ht := (orbit11_hit hc ha hb).mpr ⟨x,hx,he⟩
    exact ⟨orbit11Zero F a b,by simp [orbit11Hits,ht],by simp [orbit11Hits]⟩
  | succ j ih =>
    have ht := (orbit11_hit hc ha hb).mpr ⟨x,hx,he⟩
    let u := orbit11Zero F a b
    have hu : u ∈ Ioo a b := (orbit11_zero hc ha hb ht).1
    have hv := orbit11_interior ha hb hu
    have hr (i : ℕ) : orbit11Hits F (i+1) a b =
        insert u (orbit11Hits F i a u ∪ orbit11Hits F i u b) := by
      rw [orbit11Hits,if_pos ht]
    rw [hr,Finset.mem_insert,Finset.mem_union] at hn
    rw [hr (j+1),hr j]
    rcases lt_trichotomy x u with h|h|h
    · obtain ⟨y,hy,hn'⟩ := ih ha hv.2.le ⟨hx.1,h⟩ (fun e => hn (Or.inr (Or.inl e)))
      have hyu : y < u := (orbit11_hits_sound hc ha hv.2.le hy).1.2
      refine ⟨y,Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hy))),?_⟩
      rw [Finset.mem_insert,Finset.mem_union]
      rintro (h'|h'|h')
      · exact hyu.ne h'
      · exact hn' h'
      exact hyu.asymm (orbit11_hits_sound hc hv.1.le hb h').1.1
    · exact (hn (Or.inl h)).elim
    obtain ⟨y,hy,hn'⟩ := ih hv.1.le hb ⟨h,hx.2⟩ (fun e => hn (Or.inr (Or.inr e)))
    have hyu : u < y := (orbit11_hits_sound hc hv.1.le hb hy).1.1
    refine ⟨y,Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hy))),?_⟩
    rw [Finset.mem_insert,Finset.mem_union]
    rintro (h'|h'|h')
    · exact hyu.ne' h'
    · exact hyu.asymm (orbit11_hits_sound hc ha hv.2.le h').1.2
    exact hn' h'

end Selection
