import Run18Sequence

/-! Only the tail conclusion is needed to transfer simultaneous minima.
Replacing orders above D by 2 leaves the finite tests unchanged. -/
noncomputable section
open Real Set
namespace Selection

def Sharp18Tail (D : ℕ) (A : ℕ → ℝ) :=
  (∀ n : ℕ, 0 < n → 1 < A n) ∧
    ∀ (n : ℕ) [NeZero n], D < n → ∀ h ∈ Ioo 0 (log n), Peak18Exact n (A n) h

def sharp18Pad (D : ℕ) (A : ℕ → ℝ) (n : ℕ) := if n ≤ D then A n else 2

variable {n D d : ℕ} {A H : ℕ → ℝ} {a h : ℝ}

theorem Sharp18Tail.padded (ha : Sharp18Tail D A) : Run18Orders D (sharp18Pad D A) := by
  constructor
  · intro n hn
    unfold sharp18Pad
    split_ifs
    · exact ha.1 n hn
    norm_num
  intro n hn
  rw [sharp18Pad,if_neg hn.not_le]
  exact Or.inr (Or.inl (by norm_num))

theorem sharp18_tail_point [NeZero n] (ha : 1 < a) (hd : 0 < d)
    (ht : ∀ u ∈ Ioo 0 (log n), Peak18Exact n a u) :
    Run18Ready n a h d ∧ {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard ≤ n := by
  by_cases hh : h ∈ Ioo 0 (log n)
  · obtain ⟨_,_,_,hc,_,hs⟩ := ht h hh
    refine ⟨(run18_interior_ready hh).mpr ?_,hc.le⟩
    exact (run18_least ha hh).2.1.2 d (hs.trans_le hd)
  refine ⟨run18_edge_ready ha hh d,?_⟩
  have hn := NeZero.pos n
  rw [run18_number ha,run18Number]
  split_ifs <;> omega

theorem Sharp18Tail.point (ha : Sharp18Tail D A) (n : ℕ) [NeZero n]
    (hn : D < n) (hd : 0 < d) (h : ℝ) :
    Run18Ready n (A n) h d ∧ {p : Fin n → ℝ | Orbit11Opt true (A n) h p}.ncard ≤ n :=
  sharp18_tail_point (ha.1 n (NeZero.pos n)) hd (ha.2 n hn)

theorem Sharp18Tail.common (ha : Sharp18Tail D A) (hd : 0 < d) :
    Run18Common A H d ↔ Run18Common (sharp18Pad D A) H d := by
  constructor
  · intro h n inst
    by_cases hn : n ≤ D
    · rw [sharp18Pad,if_pos hn]
      exact h n
    have hp := ha.padded
    have ht := (run18_tail (h := H n) (hp.2 n (lt_of_not_ge hn))).2
    exact (run18_permanent_iff (hp.order n)).mp ht d hd
  intro h n inst
  rcases le_or_gt n D with hn|hn
  · simpa only [sharp18Pad,if_pos hn] using h n
  exact (ha.point n hn hd (H n)).1

end Selection
