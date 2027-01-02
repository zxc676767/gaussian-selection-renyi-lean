import Run18TailBranchFeasible
import Orbit11Dimension

/-! A follower count wins exactly when its continuous scalar profile equals the optimal width. -/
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

def tailbr18Win (n l : ℕ) (a h : ℝ) :=
  ∃ p : Fin (n+1) → ℝ, Orbit11Opt false a h p ∧ TwoPattern p 1 l

def tailbr18Pair (n d l : ℕ) (a h : ℝ) :=
  ∀ p : Fin (n+1) → ℝ, Orbit11Opt false a h p → TwoPattern p 1 d ∨ TwoPattern p 1 l

theorem tailbr18_lower (hl : 0 < l) (hn : l ≤ n) (ha : 1 < a)
    (hh : h ∈ Ioo 0 (log 2)) :
    orbit11Answer false (n+1) a h ≤ tailbr18W l a h := by
  obtain ⟨hp,he,_,hw⟩ := tailbr18_feasible hl hn ha hh
  exact (orbit11_min_bound ha hp he).trans_eq hw

theorem tailbr18_win (hl : 0 < l) (hn : l ≤ n) (ha : 1 < a)
    (hh : h ∈ Ioo 0 (log 2)) :
    tailbr18Win n l a h ↔ orbit11Answer false (n+1) a h = tailbr18W l a h := by
  constructor
  · rintro ⟨p,hp,ht⟩
    exact (hp.width12 ha).trans (tailbr18_value hl hn ha hh hp.1 hp.2.1 ht)
  intro he
  obtain ⟨hp,hf,ht,hw⟩ := tailbr18_feasible hl hn ha hh
  exact ⟨_,⟨hp,hf,(orbit11_min_test ha hp hf).mpr (hw.trans he.symm)⟩,ht⟩

theorem tailbr18_strict (hd : 0 < d) (hdn : d ≤ n) (hl : 0 < l) (hln : l ≤ n)
    (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) (hc : tailflat18Class n a h d)
    (hne : d ≠ l) : tailbr18W d a h < tailbr18W l a h := by
  obtain ⟨p,hp,_⟩ := hc.2
  have he := (tailbr18_win hd hdn ha hh).mp ⟨p,hp,((hc.1 p).mp hp).2.2⟩
  rw [← he]
  refine (tailbr18_lower hl hln ha hh).lt_of_ne ?_
  intro hw
  obtain ⟨q,hq,ht⟩ := (tailbr18_win hl hln ha hh).mpr hw
  exact hne (Nat.add_left_cancel (((hc.1 q).mp hq).2.2.support_card.symm.trans ht.support_card))

end Selection
