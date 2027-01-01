import Run18GiniBound
import Run18FloorAtom

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i : Fin n} {c : ℝ}

theorem Floor18Atom.gini18_mass (s : Floor18Atom p i c) (hn : 1 < n) (hc : c ≤ 1/2) :
    (1-p i)*(gini18C/2) ≤ gaussianWidth p := by
  have hs := s.sum (fun x => x^2)
  have hm := congrArg (fun t : ℝ => t*c) (s.mass hn).2
  dsimp only at hs hm
  have hi := (s.mass hn).1
  have he : (1-p i)/2 ≤ 1-∑ j, (p j)^2 := by
    rw [hs]
    linarith only [hm,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hi.2.le),
      mul_pos hi.1 (sub_pos.mpr hi.2)]
  rw [show (1-p i)*(gini18C/2) = gini18C*((1-p i)/2) by ring]
  exact (mul_le_mul_of_nonneg_left he gini18_pos.le).trans (gini18_lower s.law)

omit [NeZero n] in
theorem Floor18Atom.gini18_many (s : Floor18Atom p i c) (hn : 2 < n) : c ≤ 1/2 := by
  have hx : (2:ℝ) ≤ (↑(n-1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
  linarith only [(s.mass (by omega)).2,s.pos i,mul_le_mul_of_nonneg_right hx s.low.le]

end Selection
