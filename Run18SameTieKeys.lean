import Run18SameBranchResult
import Run18TwinTiesResult
import Fill15Final

/-! A second orbit at the same support needs both the distinguished left code and the usual right code. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {i j : ℕ} {p q : Fin n → ℝ} [NeZero n]

def sametie18Size (h : ℝ) (i : ℕ) : ℕ := if i = 0 then ⌈exp h⌉₊ else i

theorem sametie18_size (ha : 1 < α) (hi : i ∈ fill15Keys n α h) :
    sametie18Size h i ∈ Orbit11Supports false n α h := by
  rw [orbit11_supports_iff ha,gaussian15_support ha,sametie18Size]
  rcases fill15_range (fill15_key.mp hi) with H|H
  · rw [if_pos H.1]
    exact H.2.2.2
  rw [if_neg H.1.ne']
  exact H.2

omit [NeZero n] in
theorem sametie18_codes (hne : i ≠ j)
    (he : sametie18Size h i = sametie18Size h j)
    (hi : i ∈ fill15Keys n α h) (hj : j ∈ fill15Keys n α h) :
    0 ∈ fill15Keys n α h ∧ ⌈exp h⌉₊ ∈ fill15Keys n α h := by
  unfold sametie18Size at he
  split_ifs at he with h₁ h₂ h₃
  · exact (hne (h₁.trans h₂.symm)).elim
  · exact ⟨h₁ ▸ hi,he.symm ▸ hj⟩
  · exact ⟨h₃ ▸ hj,he ▸ hi⟩
  exact (hne he).elim

end Selection
