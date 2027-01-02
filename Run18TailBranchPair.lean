import Run18TailBranchScore

/-! An exact two-profile rule when all other follower counts have been excluded. -/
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

def tailbr18Tie (n d l : ℕ) (a h : ℝ) :=
  tailbr18Pair n d l a h ∧ tailbr18Win n d a h ∧ tailbr18Win n l a h

theorem tailbr18_min (hd : 0 < d) (hdn : d ≤ n) (hl : 0 < l) (hln : l ≤ n)
    (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) (ht : tailbr18Pair n d l a h) :
    orbit11Answer false (n+1) a h = min (tailbr18W d a h) (tailbr18W l a h) := by
  refine le_antisymm (le_min (tailbr18_lower hd hdn ha hh) (tailbr18_lower hl hln ha hh)) ?_
  obtain ⟨hp,he,_⟩ := tailbr18_feasible hd hdn ha hh
  have hv : h ∈ Icc (0:ℝ) (log ((n+1:ℕ):ℝ)) :=
    ⟨hh.1.le,he.symm.trans_le (entropy_le_log hp ha)⟩
  obtain ⟨p,ho⟩ := orbit11_min_achieved ha hv
  rcases ht p ho with ht|ht
  · exact (min_le_left _ _).trans_eq ((tailbr18_win hd hdn ha hh).mp ⟨p,ho,ht⟩).symm
  exact (min_le_right _ _).trans_eq ((tailbr18_win hl hln ha hh).mp ⟨p,ho,ht⟩).symm

theorem tailbr18_compare (hd : 0 < d) (hdn : d ≤ n) (hl : 0 < l) (hln : l ≤ n)
    (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) (ht : tailbr18Pair n d l a h) :
    (tailbr18Win n d a h ↔ tailbr18W d a h ≤ tailbr18W l a h) ∧
    (tailbr18Win n l a h ↔ tailbr18W l a h ≤ tailbr18W d a h) := by
  rw [tailbr18_win hd hdn ha hh,tailbr18_win hl hln ha hh,
    tailbr18_min hd hdn hl hln ha hh ht,min_eq_left_iff,min_eq_right_iff]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem tailbr18_tie (hd : 0 < d) (hdn : d ≤ n) (hl : 0 < l) (hln : l ≤ n)
    (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) (ht : tailbr18Pair n d l a h) :
    tailbr18Tie n d l a h ↔ tailbr18W d a h = tailbr18W l a h := by
  obtain ⟨h1,h2⟩ := tailbr18_compare hd hdn hl hln ha hh ht
  exact ⟨fun h => le_antisymm (h1.mp h.2.1) (h2.mp h.2.2),
    fun e => ⟨ht,h1.mpr e.le,h2.mpr e.ge⟩⟩

end Selection
