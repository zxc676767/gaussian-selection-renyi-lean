import Run18ValueCompare
import TwoLevelLaw

/-! A distinguished atom and a constant residual row. No ordering is
required, so the row includes both endpoint orientations and the uniform law. -/
noncomputable section
open Real Finset
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i : Fin n} {c a h : ℝ}

structure Floor18Atom (p : Fin n → ℝ) (i : Fin n) (c : ℝ) : Prop where
  law : Law p
  pos : ∀ j, 0 < p j
  low : 0 < c
  flat : ∀ j, j ≠ i → p j = c

theorem Floor18Atom.sum (s : Floor18Atom p i c) (f : ℝ → ℝ) :
    (∑ j, f (p j)) = f (p i) + (↑(n-1 : ℕ) : ℝ)*f c := by
  rw [←add_sum_erase _ _ (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, f (p j)) = ∑ _j ∈ univ.erase i, f c :=
    sum_congr rfl fun j hj => congrArg f (s.flat j (mem_erase.mp hj).1)
  rw [he,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Floor18Atom.mass (s : Floor18Atom p i c) (hn : 1 < n) :
    p i ∈ Set.Ioo (0:ℝ) 1 ∧ (↑(n-1 : ℕ) : ℝ)*c = 1-p i := by
  have hs := s.sum id
  simp only [id_eq,s.law.2] at hs
  have hp := mul_pos (show 0 < (↑(n-1 : ℕ) : ℝ) by exact Nat.cast_pos.mpr (by omega)) s.low
  exact ⟨⟨s.pos i,by linarith only [hs,hp]⟩,by linarith only [hs]⟩

theorem Floor18Atom.power (s : Floor18Atom p i c) (hn : 1 < n) (ha : 1 < a)
    (he : entropy a p = h) :
    twoPower 1 (n-1) a (p i) = exp ((1-a)*h) := by
  have hm : (↑(n-1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twoPower,Nat.cast_one,div_one,one_mul,←(s.mass hn).2,mul_div_cancel_left₀ _ hm]
  exact (s.sum (fun x => x^a)).symm.trans ((entropy_fiber_eq_power s.law ha h).mp he)

theorem Floor18Atom.charge (s : Floor18Atom p i c) (hn : 1 < n) (w : Fin n → ℝ) :
    (∑ j, p j*w j) = p i*w i + (1-p i)*value18A i w := by
  have hm : (↑(n-1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (∑ j ∈ univ.erase i, p j*w j) = c*∑ j ∈ univ.erase i, w j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => congrArg (·*w j) (s.flat j (mem_erase.mp hj).1)
  rw [←add_sum_erase _ _ (mem_univ i),he,value18A,←(s.mass hn).2,
    mul_comm (↑(n-1 : ℕ) : ℝ) c,mul_assoc c,mul_div_cancel₀ _ hm]

end Selection
