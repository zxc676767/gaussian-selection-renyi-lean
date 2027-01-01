import Run18Simul

/-! The least additive constant for the number of labeled maximizers
over the entire sequence. The tail contributes no excess over n. -/
noncomputable section
open Real Set
namespace Selection

def run18Excess (D : ℕ) (A H : ℕ → ℝ) :=
  (Finset.Icc 1 D).sup fun n => run18FastCount n (A n) (H n) - n

def run18Maxima (A H : ℕ → ℝ) (n : ℕ) [NeZero n] :=
  {p : Fin n → ℝ | Orbit11Opt true (A n) (H n) p}

variable {D : ℕ} {A H : ℕ → ℝ} {C : ℕ}

theorem run18_excess_iff (ha : Run18Orders D A) :
    run18Excess D A H ≤ C ↔ ∀ (n : ℕ) [NeZero n], (run18Maxima A H n).ncard ≤ n+C := by
  rw [run18Excess,Finset.sup_le_iff]
  constructor
  · intro h n inst
    rw [run18Maxima,run18_fast_number (ha.order n)]
    have hp := NeZero.pos n
    rcases le_or_gt n D with hl|hl
    · have hh := h n (Finset.mem_Icc.mpr ⟨hp,hl⟩)
      exact by omega
    exact (run18_tail (h := H n) (ha.2 n hl)).1.trans
      (Nat.le_add_right _ _)
  intro h n hn
  haveI : NeZero n := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hn).1⟩
  have hh := h n
  rw [run18Maxima,run18_fast_number (ha.order n)] at hh
  exact by omega

theorem run18_excess (ha : Run18Orders D A) (H : ℕ → ℝ) :
    IsLeast {C : ℕ | ∀ (n : ℕ) [NeZero n], (run18Maxima A H n).ncard ≤ n+C}
      (run18Excess D A H) :=
  ⟨(run18_excess_iff ha).mp le_rfl,fun _ h => (run18_excess_iff ha).mpr h⟩

theorem run18_common_list (ha : Run18Orders D A) (H : ℕ → ℝ) (n : ℕ) [NeZero n] :
    let d := run18Together D A H
    (↑(run18Solver n (A n) (H n) d) : Set (Fin n → ℝ)) = run18Maxima A H n ∧
      (run18Solver n (A n) (H n) d).card ≤ n + run18Excess D A H := by
  have he := (run18_together ha H).1.2 n
  refine ⟨he,?_⟩
  rw [←Set.ncard_coe_Finset,show
    (↑(run18Solver n (A n) (H n) (run18Together D A H)) : Set (Fin n → ℝ)) =
      run18Maxima A H n from he]
  exact (run18_excess ha H).1 n

end Selection
