import Orbit11Hits
import Orbit11Angle

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F : ℝ → ℝ} {a b : ℝ} {d : ℕ}

/-- A threshold test for an arbitrary requested number of distinct
zeros. It also applies to infinitely many and nonisolated zeros. -/
theorem orbit11_hits_iff (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1) :
    d ≤ (orbit11Hits F d a b).card ↔
      ∃ S : Finset ℝ, d ≤ S.card ∧ ∀ x ∈ S, x ∈ Ioo a b ∧ F x = 0 := by
  constructor
  · exact fun h => ⟨_,h,fun _ hx => orbit11_hits_sound hc ha hb hx⟩
  rintro ⟨S,hS,h⟩
  by_cases hsub : S ⊆ orbit11Hits F d a b
  · exact hS.trans (Finset.card_le_card hsub)
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp hsub
  exact orbit11_hits_size hc ha hb (h x hx).1 (h x hx).2 hn

theorem orbit11_hits_complete (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hcap : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Ioo a b ∧ F x = 0) → S.card ≤ d)
    (x : ℝ) : x ∈ orbit11Hits F d a b ↔ x ∈ Ioo a b ∧ F x = 0 := by
  refine ⟨orbit11_hits_sound hc ha hb,?_⟩
  intro hx
  by_contra hn
  have he := orbit11_hits_size hc ha hb hx.1 hx.2 hn
  have hs : (insert x (orbit11Hits F d a b)).card ≤ d := by
    apply hcap
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact hx
    exact orbit11_hits_sound hc ha hb h
  rw [Finset.card_insert_of_not_mem hn] at hs
  omega

variable {k l m : ℕ} {α h : ℝ}

theorem orbit11_root_count (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ha : 1 < α) (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    d ≤ (orbit11Hits (orbit11Residual k l m α h) d 0 1).card ↔
      ∃ S : Finset ℝ, d ≤ S.card ∧ ∀ x ∈ S, Orbit11Root k l m α h x := by
  rw [orbit11_hits_iff (orbit11_residual_cont hk hm ha lo hi) le_rfl le_rfl]
  constructor
  · rintro ⟨S,hn,hs⟩
    refine ⟨S,hn,?_⟩
    intro x hx
    obtain ⟨⟨h₁,h₂⟩,he⟩ := hs x hx
    exact ⟨⟨hk,hm,h₁,h₂⟩,lo,hi,fun e => (hl.ne' e).elim,fun _ => he⟩
  rintro ⟨S,hn,hs⟩
  exact ⟨S,hn,fun x hx => ⟨⟨(hs x hx).shape.middle,(hs x hx).shape.bound⟩,
    (hs x hx).triple hl⟩⟩

end Selection
