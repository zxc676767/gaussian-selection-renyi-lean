import Run18RateEventResult
import Run18RateTransferDown

/-! Define the candidate for support sizes r+2 and r+3 using only the smallest dimension in which both sizes are available. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def rateuniversal18Index (r : ℕ) : Fin (r+2-1) := ⟨r,by omega⟩

def rateuniversal18H (r : ℕ) (u : ℝ) := rateevent18H (r+2) u (rateuniversal18Index r)

def rateuniversal18Tie (n r : ℕ) (u h : ℝ) : Prop :=
  0 < h ∧ r+2 ∈ trsupp18Sizes n u h ∧ r+3 ∈ trsupp18Sizes n u h

theorem rateuniversal18_reduce {r : ℕ} (hu : 0 < u) (ht : rateuniversal18Tie n r u h) :
    h ∈ Ioo 0 (log ↑(r+2+1 : ℕ)) ∧ r+2 ∈ trsupp18Sizes (r+2) u h ∧
      r+3 ∈ trsupp18Sizes (r+2) u h := by
  have hd : r+2 ≤ n := by
    obtain ⟨p,_,he⟩ := ht.2.2
    have hh := Finset.card_le_univ (positiveSupport p)
    rw [Fintype.card_fin,he] at hh
    omega
  have hp : h ≤ log ↑(r+2 : ℕ) := by
    obtain ⟨p,ho,he⟩ := ht.2.1
    rw [← ho.2.1,← he]
    exact entropy_le_log_support ho.1 (lt_add_of_pos_right _ hu)
  have hl : log ↑(r+2 : ℕ) < log ↑(r+2+1 : ℕ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self (r+2))
  exact ⟨⟨ht.1,hp.trans_lt hl⟩,(ratetransfer18_down hu hd (by omega) ht.2.1).1,
    (ratetransfer18_down hu hd (by omega) ht.2.2).1⟩

end Selection
