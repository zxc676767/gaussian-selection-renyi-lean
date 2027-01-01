import Bound17Box

noncomputable section
namespace Selection

abbrev Dot17Vector := ℕ → ℕ → ℕ

def dot17Factor (m : ℕ) : ℝ := (m:ℝ)/10^36
def dot17T (k i : ℕ) := quad17Point k (quad17X i)
def dot17K (k i : ℕ) := quad17W i * d17Weight (dot17T k i)

def Dot17Weights (w : Dot17Vector) : Prop :=
  ∀ k < 28, ∀ i < 64, dot17Factor (w k i) ≤ 20 ∧
    |dot17K k i - dot17Factor (w k i)| ≤ 1/10^36

def Dot17Phi (u : Dot17Vector) (a : ℝ) : Prop :=
  ∀ k < 28, ∀ i < 64, dot17Factor (u k i) ≤ 1 ∧
    |gaussianPhi (dot17T k i+a) - dot17Factor (u k i)| ≤ 1/10^36

theorem dot17_nonneg (m : ℕ) : 0 ≤ dot17Factor m := by unfold dot17Factor; positivity

theorem dot17_mul {x y u v a b s t : ℝ}
    (hx : |x-u| ≤ s) (hy : |y-v| ≤ t) (hu : |u| ≤ a) (hv : |y| ≤ b) :
    |x*y-u*v| ≤ s*b+a*t := by
  rw [show x*y-u*v = (x-u)*y+u*(y-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hu hy (abs_nonneg _) ((abs_nonneg _).trans hu))

theorem dot17_term {w u v : Dot17Vector} {a b : ℝ}
    (hw : Dot17Weights w) (hu : Dot17Phi u a) (hv : Dot17Phi v b)
    {k i : ℕ} (hk : k < 28) (hi : i < 64) :
    |quad17W i * quad17G a b (dot17T k i) -
      (↑(w k i * u k i * v k i):ℝ) / 10^108| ≤ 41/10^36 := by
  obtain ⟨h1,h2⟩ := hw k hk i hi
  obtain ⟨h3,h4⟩ := hu k hk i hi
  have he (t : ℝ) : |gaussianPhi t| ≤ 1 := by
    rw [abs_of_pos (gaussianPhi_pos _)]
    exact gaussianPhi_le_one _
  have h5 := dot17_mul h4 (hv k hk i hi).2
    ((abs_of_nonneg (dot17_nonneg _)).trans_le h3) (he _)
  have h6 := dot17_mul h2 h5 ((abs_of_nonneg (dot17_nonneg _)).trans_le h1)
    (show |gaussianPhi (dot17T k i+a)*gaussianPhi (dot17T k i+b)| ≤ 1 by
      rw [abs_mul]
      exact (mul_le_mul (he _) (he _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hs : dot17Factor (w k i)*(dot17Factor (u k i)*dot17Factor (v k i)) =
      (↑(w k i * u k i * v k i):ℝ) / 10^108 := by
    unfold dot17Factor
    push_cast
    ring
  rw [←hs,quad17G,←mul_assoc,←mul_assoc]
  rw [dot17K,←mul_assoc] at h6
  exact h6.trans (by norm_num)

end Selection
