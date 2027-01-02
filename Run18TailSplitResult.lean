import Run18TailSplitUniform
import Run18TailSplitLayer

/-! The exact split classification and count on compact subsets above the upper transition. The winning parameter count is kept explicit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

variable {c : ℕ}

theorem tailsplit18_result (hc : 1 ≤ c) {K : Set ℝ} (hK : IsCompact K)
    (hk : ∀ m ∈ K, 0 < m ∧ splitgain18Threshold c < m) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∀ h, centerlaw18M u h ∈ K →
      let N := c+1+1
      let D := run18First N (1+u) h
      let k := run18Weight N 1 1 (1+u) h D
      (∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p → tailsplit18Shape p) ∧
      0 < k ∧ (tailsplit18Roots c (1+u) h).ncard = k ∧
      {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h p}.ncard = N*(c+1)*k := by
  obtain ⟨δ,hd,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (tailsplit18_uniform hc hK hk)
  refine ⟨δ,hd,?_⟩
  intro u hu h hh
  obtain ⟨ha,h0,hs⟩ := he hu h hh
  obtain ⟨hf,hn,ht⟩ := tailsplit18_count hc ha h0 hs
  have hw := tailsplit18_weight hc ha h0 hs
  have hp := (Set.ncard_pos hf).mpr hn
  exact ⟨hs,hp.trans_eq hw,hw,ht.trans (congrArg (fun k => (c+1+1)*(c+1)*k) hw)⟩

end Selection
