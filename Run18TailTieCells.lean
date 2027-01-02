import Run18TailFlatResult

/-! An open cell between neighboring cuts contains no lower transition. The artificial zeroth cut is zero. -/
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

theorem tailtie18_zero : rung18Next 0 = 0 := by
  simp [rung18Next,rung18Cut]

theorem tailtie18_lt (hl : l < d) : rung18Next l < rung18Next d := by
  rcases Nat.eq_zero_or_pos l with rfl|he
  · rw [tailtie18_zero]
    exact rung18_positive hl (Nat.succ_pos d)
  exact rung18_step he hl

theorem tailtie18_cell [NeZero n] (hd : 0 < d) (hn : d ≤ n)
    (hm : m ∈ Ioo (rung18Next (d-1)) (rung18Next d)) :
    0 < m ∧ tailflat18Off n m ∧ rung18Index n m = d := by
  have h0 : 0 ≤ rung18Next (d-1) := by
    unfold rung18Next rung18Cut
    positivity
  have hp := h0.trans_lt hm.1
  have hx : tailflat18Off n m := by
    intro j _ _
    rcases lt_or_ge j d with hj|hj
    · exact (lt_of_le_of_lt ((show StrictMono rung18Next from
        fun _ _ hl => tailtie18_lt hl).monotone (show j ≤ d-1 by omega)) hm.1).ne'
    exact (hm.2.trans_le ((show StrictMono rung18Next from
      fun _ _ hl => tailtie18_lt hl).monotone hj)).ne
  have hw : Rung18Win n m d :=
    (rung18_win hp hd hn).mpr ⟨fun _ => hm.1.le,fun _ => hm.2.le⟩
  exact ⟨hp,hx,(tailflat18_unique hp hx hw).symm⟩

end Selection
