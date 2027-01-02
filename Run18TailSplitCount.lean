import Run18TailSplitShape
import Run18Count

/-! Count all labelled maxima, allowing more than one winning parameter in the split family. -/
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

def tailsplit18Roots (c : ℕ) (a h : ℝ) := run18Roots (c+1+1) 1 1 c a h

theorem tailsplit18_count (hc : 1 ≤ c) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hs : ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true a h p → tailsplit18Shape p) :
    (tailsplit18Roots c a h).Finite ∧ (tailsplit18Roots c a h).Nonempty ∧
      {p : Fin (c+1+1) → ℝ | Orbit11Opt true a h p}.ncard =
        (c+1+1)*(c+1)*(tailsplit18Roots c a h).ncard := by
  have hn := lowends18_entropy (show 3 ≤ c+1+1 by omega) hh
  have he : {p : Fin (c+1+1) → ℝ | Orbit11Opt true a h p} =
      run18Winners (c+1+1) 1 1 c a h := by
    ext p
    exact ⟨fun hp => ⟨hp,Or.inr (hs p hp)⟩,fun hp => hp.1⟩
  refine ⟨run18_roots_finite ha h (by omega),?_,?_⟩
  · obtain ⟨p,hp⟩ := orbit12_achieved (n:=c+1+1) true ha (Ioo_subset_Icc_self hn)
    have hv : p ∈ run18Winners (c+1+1) 1 1 c a h := ⟨hp,Or.inr (hs p hp)⟩
    obtain ⟨_,u,hu,_⟩ := run18_extract ha hn hc hv
    exact ⟨u,hu⟩
  rw [he,run18_row_count ha hn (by omega) hc,Nat.choose_one_right,Nat.add_sub_cancel,
    Nat.choose_one_right]
  rfl

end Selection
