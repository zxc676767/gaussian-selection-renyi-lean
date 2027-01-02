import Run18RootMomentResult

/-! Two separated winners cannot occupy the same pair of consecutive ranks. This uses sets of angles, counting each zero only once. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory
variable {v y : ℝ}

def phasehalf18Rank (B : Finset ℝ) (x : ℝ) := (B.filter fun t => t < x).card

theorem phasehalf18_lt {B : Finset ℝ} (hx : x ∈ B) (hxy : x < y) :
    phasehalf18Rank B x < phasehalf18Rank B y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz,hzx.trans hxy⟩
  intro he
  exact lt_irrefl x (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hx,hxy⟩))).2

theorem phasehalf18_below {B : Finset ℝ} (hx : x ∈ B) :
    phasehalf18Rank B x < B.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun h => lt_irrefl x (Finset.mem_filter.mp (h hx)).2⟩

theorem phasehalf18_card {A B : Finset ℝ} (hs : A ⊆ B)
    (hg : ∀ x ∈ A, ∀ y ∈ A, x < y → ∃ t ∈ B, x < t ∧ t < y) :
    A.card ≤ (B.card + 1) / 2 := by
  let f := fun x => phasehalf18Rank B x / 2
  have he (x : ℝ) (hx : x ∈ A) (y : ℝ) (hy : y ∈ A) (h : x < y) : f x < f y := by
    obtain ⟨z,hz,h₁,h₂⟩ := hg x hx y hy h
    have hu := phasehalf18_lt (hs hx) h₁
    have hv := phasehalf18_lt hz h₂
    unfold f
    omega
  have hi : Set.InjOn f (A : Set ℝ) := by
    intro x hx y hy heq
    rcases lt_trichotomy x y with h|h|h
    · exact ((he x hx y hy h).ne heq).elim
    · exact h
    exact ((he y hy x hx h).ne heq.symm).elim
  have hb : A.image f ⊆ Finset.range ((B.card+1)/2) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_range.mpr
    have h := phasehalf18_below (hs hy)
    unfold f
    omega
  simpa only [Finset.card_image_of_injOn hi,Finset.card_range] using Finset.card_le_card hb

end Selection
