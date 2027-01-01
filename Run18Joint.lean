import Run18Family

/-! Common positive layers for a prescribed infinite sequence of inputs. -/
noncomputable section
open Real Set
namespace Selection

def Run18Orders (D : ℕ) (A : ℕ → ℝ) :=
  (∀ n : ℕ, 0 < n → 1 < A n) ∧ ∀ n > D, Run18Easy n (A n)

def Run18Common (A H : ℕ → ℝ) (d : ℕ) :=
  ∀ (n : ℕ) [NeZero n], Run18Ready n (A n) (H n) d

def Run18Finite (D : ℕ) (A H : ℕ → ℝ) (d : ℕ) :=
  ∀ n ∈ Finset.Icc 1 D, Run18Check n (A n) (H n) d

def run18Uniform (D : ℕ) (A H : ℕ → ℝ) :=
  max 1 ((Finset.Icc 1 D).sup fun n => (run18FastDepth n (A n) (H n)).2)

variable {D : ℕ} {A H : ℕ → ℝ} {d n : ℕ}

theorem Run18Orders.order (h : Run18Orders D A) (n : ℕ) [NeZero n] : 1 < A n :=
  h.1 n (NeZero.pos n)

theorem run18_finite (ha : Run18Orders D A) (hd : 0 < d) :
    Run18Common A H d ↔ Run18Finite D A H d := by
  constructor
  · intro h n hn
    haveI : NeZero n := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hn).1⟩
    exact (run18_check_iff (ha.order n)).mpr (h n)
  intro h n inst
  have hn := NeZero.pos n
  rcases le_or_gt n D with hl|hl
  · exact (run18_check_iff (ha.order n)).mp (h n (Finset.mem_Icc.mpr ⟨hn,hl⟩))
  have ht := (run18_tail (h := H n) (ha.2 n hl)).2
  exact (run18_permanent_iff (ha.order n)).mp ht d hd

theorem run18_uniform_iff (ha : Run18Orders D A) :
    run18Uniform D A H ≤ d ↔ 0 < d ∧ ∀ j ≥ d, Run18Common A H j := by
  rw [run18Uniform,max_le_iff,Finset.sup_le_iff]
  constructor
  · rintro ⟨hd,ht⟩
    refine ⟨hd,fun j hj => (run18_finite ha (lt_of_lt_of_le hd hj)).mpr ?_⟩
    intro n hn
    haveI : NeZero n := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hn).1⟩
    exact (run18_check_iff (ha.order n)).mpr ((run18_permanent_iff
      (ha.order n)).mp (ht n hn) j hj)
  rintro ⟨hd,ht⟩
  refine ⟨hd,?_⟩
  intro n hn
  haveI : NeZero n := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hn).1⟩
  exact (run18_permanent_iff (ha.order n)).mpr fun j hj => ht j hj n

end Selection
