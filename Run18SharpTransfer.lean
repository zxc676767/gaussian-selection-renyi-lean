import Run18SharpTail

/-! Transfer both minima and the optimal count constant to the given
sequence without changing any order used in the finite computation. -/
noncomputable section
open Real Set
namespace Selection

variable {D : ℕ} {A H : ℕ → ℝ}

theorem Sharp18Tail.count (ha : Sharp18Tail D A) (K : ℕ) :
    (∀ (n : ℕ) [NeZero n], (run18Maxima A H n).ncard ≤ n+K) ↔
    (∀ (n : ℕ) [NeZero n], (run18Maxima (sharp18Pad D A) H n).ncard ≤ n+K) := by
  constructor
  · intro h n inst
    rcases le_or_gt n D with hn|hn
    · simpa only [run18Maxima,sharp18Pad,if_pos hn] using h n
    rw [run18Maxima,run18_fast_number (ha.padded.order n)]
    exact (run18_tail (h := H n) (ha.padded.2 n hn)).1.trans (Nat.le_add_right _ _)
  intro h n inst
  rcases le_or_gt n D with hn|hn
  · simpa only [run18Maxima,sharp18Pad,if_pos hn] using h n
  exact (ha.point n hn (show 0 < (1:ℕ) by decide) (H n)).2.trans (Nat.le_add_right _ _)

theorem sharp18_sequence (ha : Sharp18Tail D A) (H : ℕ → ℝ) :
    let P := sharp18Pad D A
    IsLeast {d : ℕ | 0 < d ∧ Run18Common A H d} (run18Together D P H) ∧
    IsLeast {d : ℕ | 0 < d ∧ ∀ j ≥ d, Run18Common A H j} (run18Uniform D P H) ∧
    IsLeast {K : ℕ | ∀ (n : ℕ) [NeZero n], (run18Maxima A H n).ncard ≤ n+K}
      (run18Excess D P H) ∧
    ∀ (n : ℕ) [NeZero n], (↑(run18Solver n (A n) (H n) (run18Together D P H)) :
      Set (Fin n → ℝ)) = run18Maxima A H n := by
  obtain ⟨hf,hg,hk,_⟩ := run18_sequence ha.padded H
  have hd := hf.1.1
  have hf' := (ha.common hd).mpr hf.1.2
  refine ⟨⟨⟨hd,hf'⟩,?_⟩,⟨⟨hg.1.1,?_⟩,?_⟩,⟨(ha.count _).mpr hk.1,?_⟩,hf'⟩
  · rintro d ⟨h,h'⟩
    exact hf.2 ⟨h,(ha.common h).mp h'⟩
  · intro j hj
    exact (ha.common (hg.1.1.trans_le hj)).mpr (hg.1.2 j hj)
  · rintro d ⟨h,h'⟩
    exact hg.2 ⟨h,fun j hj => (ha.common (h.trans_le hj)).mp (h' j hj)⟩
  intro k h
  exact hk.2 ((ha.count k).mp h)

end Selection
