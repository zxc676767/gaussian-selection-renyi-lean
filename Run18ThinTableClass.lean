import Run18TinyTableClass

/-! The global classification follows from an explicit support gap and a bound on the number of available follower slots. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thintable18_class {r : ℕ} (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) (hn : 0 < n)
    (he : (n:ℝ) ≤ exp (a*centerlaw18K u))
    (ht : ∀ l : ℕ, 0 < l → l ≤ r+1 → ordouter18Law l 1 u (ratewindow18H l u))
    (hs : ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 ∨
        exp (a*centerlaw18K u) < (((positiveSupport p).card-1:ℕ):ℝ)) :
    tinytable18Law n (min n (r+1)) u h ∧
    ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hf (p : Fin (n+1) → ℝ) : (positiveSupport p).card ≤ n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  have hb (p : Fin (n+1) → ℝ) (ho : Orbit11Opt false (1+u) h p) :
      (positiveSupport p).card ≤ r+2 := by
    have hw := hf p
    apply (hs p ho).resolve_right
    exact not_lt_of_ge ((Nat.cast_le.mpr (show (positiveSupport p).card-1 ≤ n by omega)).trans he)
  refine ⟨?_,hb⟩
  have hl := lt_min hn (Nat.succ_pos r)
  apply tinytable18_class hu hh hl (min_le_left _ _) (ht _ hl (min_le_right _ _))
  intro p ho
  have hv := hb p ho
  have hw := hf p
  omega

end Selection
