import Run18TraceLawResult

/-! The comparison property of the actual widths and its deterministic consequences for a tie. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trcross18Single (n l : ℕ) (u : ℝ) (K : Set ℝ) : Prop :=
  ∀ x y, centerlaw18M u x ∈ K → centerlaw18M u y ∈ K → x < y →
    tailbr18W l (1+u) x ≤ tailbr18W n (1+u) x → tailbr18W l (1+u) y < tailbr18W n (1+u) y

theorem trcross18_sides {K : Set ℝ} (hs : trcross18Single n l u K)
    (hh : centerlaw18M u h ∈ K) (ht : tailbr18W n (1+u) h = tailbr18W l (1+u) h)
    (hx : centerlaw18M u x ∈ K) :
    (x < h → tailbr18W n (1+u) x < tailbr18W l (1+u) x) ∧
    (h < x → tailbr18W l (1+u) x < tailbr18W n (1+u) x) ∧
    (tailbr18W n (1+u) x = tailbr18W l (1+u) x ↔ x = h) := by
  have ha : x < h → tailbr18W n (1+u) x < tailbr18W l (1+u) x :=
    fun he => lt_of_not_ge fun hg => (hs x h hx hh he hg).ne ht.symm
  have hb : h < x → tailbr18W l (1+u) x < tailbr18W n (1+u) x :=
    fun he => hs h x hh hx he ht.ge
  refine ⟨ha,hb,?_,by rintro rfl; exact ht⟩
  intro he
  exact le_antisymm (le_of_not_gt fun hz => (hb hz).ne he.symm)
    (le_of_not_gt fun hz => (ha hz).ne he)

theorem trcross18_unique {K : Set ℝ} (hs : trcross18Single n l u K) :
    {h | centerlaw18M u h ∈ K ∧ tailbr18W n (1+u) h = tailbr18W l (1+u) h}.Subsingleton := by
  intro x hx y hy
  exact (trcross18_sides hs hy.1 hy.2 hx.1).2.2.mp hx.2

end Selection
