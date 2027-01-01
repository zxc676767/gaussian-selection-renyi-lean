import Rank8Elementary
import Bound11Final
import Run18Single
import Full18Count

/-! Exact maximizers on the union of the one-heavy regimes. -/
noncomputable section
open Real Set SharpGap
namespace Selection

def Peak18Range (n : ℕ) (a : ℝ) :=
  rankQRange n a ∨ triadOrder ≤ a ∨ (n ≠ 3 ∧ 1.23 ≤ a)

variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem peak18_pattern (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : Peak18Range n a) (p : Fin n → ℝ) (ho : Orbit11Opt true a h p) :
    TwoPattern p 1 (n-1) := by
  have hQ : ∃ Q ∈ fullList n a h, TwoPattern Q 1 (n-1) ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy a q = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy a r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = Q ∘ σ := by
    rcases hr with h1|h2|⟨hn,h3⟩
    · exact gaussian_rank_Q ha hh.1 hh.2 h1
    · exact gaussian_bound11_Q h2 hh.1 hh.2
    exact slide11_phase_max_Q ha hh.1 hh.2 slide11_closed h3 (fun e => (hn e).elim)
  obtain ⟨Q,_,ht,hall⟩ := hQ
  obtain ⟨σ,rfl⟩ := (hall p).mp ho
  exact ht.perm σ

theorem peak18_binary (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : Peak18Range n a) (p : Fin n → ℝ) (ho : Orbit11Opt true a h p) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨x,y,ht⟩ := peak18_pattern ha hh hr p ho
  apply rank_two_labels (x := x) (y := y)
  intro i hi
  rcases ht.2.2.2.2 i with h1|h2|h3
  · exact Or.inl h1
  · exact Or.inr h2
  exact (hi.ne' h3).elim

end Selection

