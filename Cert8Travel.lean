import Cert8Seed
import Cert8Turn

/-! Integer recurrences for all angular factors of all 384 nodes. -/
noncomputable section
open Real
namespace Selection

def cert8Exact (n : ℕ) : ℂ :=
  ⟨cert8Den*cos (n*cert8Theta0),cert8Den*sin (n*cert8Theta0)⟩

theorem cert8_exact_norm (n : ℕ) : ‖cert8Exact n‖ = cert8Den := by
  apply (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [cert8Exact]
  rw [show ∀ a b c : ℝ, a*b*(a*b)+a*c*(a*c) = a^2*(c^2+b^2) by intros;ring,
    sin_sq_add_cos_sq,mul_one]

theorem cert8_exact_next (n : ℕ) :
    (cert8Den:ℂ)*cert8Exact (n+1) = cert8Exact n*cert8Exact 1 := by
  apply Complex.ext <;> simp [cert8Exact,add_mul,cos_add,sin_add] <;> ring

theorem cert8_initial_error : ‖cert8Exact 1-cert8Rotation‖ ≤ 1+1000 := by
  obtain ⟨h1,h2,h3,h4⟩ := cert8_initial
  apply cert8_norm_box <;> simp only [cert8Exact,cert8Rotation,Complex.sub_re,Complex.sub_im,
    Nat.cast_one,one_mul] <;> linarith

theorem cert8_accumulation (n : ℕ) :
    ‖cert8Exact n-cert8Point n‖ ≤ n*(1001+2:ℝ) := by
  induction n with
  | zero =>
    have h : cert8Exact 0 = cert8Point 0 := by apply Complex.ext <;> simp [cert8Exact,cert8Point,cert8Phase]
    simp [h]
  | succ n ih =>
    have hd : 0 < (cert8Den:ℝ) := Nat.cast_pos.mpr cert8_den_pos
    apply le_of_mul_le_mul_left _ hd
    rw [← Complex.norm_natCast cert8Den,← norm_mul,mul_sub,cert8_exact_next]
    have hx : cert8Exact n*cert8Exact 1 - cert8Den*cert8Point (n+1) =
        ((cert8Exact n-cert8Point n)*cert8Rotation +
          cert8Exact n*(cert8Exact 1-cert8Rotation)) +
          (cert8Point n*cert8Rotation-cert8Den*cert8Point (n+1)) := by ring
    rw [hx]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (cert8_round n)).trans
    rw [norm_mul,norm_mul,cert8_exact_norm,Complex.norm_natCast,Nat.cast_succ]
    have h1 := mul_le_mul ih cert8_rotation (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left cert8_initial_error hd.le
    linarith only [h1,h2]

def cert8Trig (n : ℕ) : ℝ := ((cert8Phase (n%1536)).1:ℝ)/cert8Den

theorem cert8_reduced_cos (n : ℕ) :
    cos ((n:ℝ)*cert8Theta0) = cos ((n%1536:ℕ)*cert8Theta0) := by
  have h : ((n%1536:ℕ):ℝ) + 1536*((n/1536:ℕ):ℝ) = n :=
    by exact_mod_cast Nat.mod_add_div n 1536
  have h' := congrArg (fun t => t*π) h
  dsimp only at h'
  rw [show (n:ℝ)*cert8Theta0 =
     ((n%1536:ℕ):ℝ)*cert8Theta0 + ((n/1536:ℕ):ℝ)*(2*π) by
      unfold cert8Theta0
      linarith only [h'],cos_add_nat_mul_two_pi]

theorem cert8_trig (n : ℕ) : |cos ((n:ℝ)*cert8Theta0)-cert8Trig n| ≤ 1/10^120 := by
  let j := n%1536
  have hj : (j:ℝ) ≤ 1536 := by exact_mod_cast (Nat.mod_lt n (by decide : 0 < 1536)).le
  have he := cert8_accumulation j
  have hp : |(cert8Den:ℝ)*cos (j*cert8Theta0)-((cert8Phase j).1:ℝ)| ≤ j*(1001+2:ℝ) := by
    have ha : |(cert8Exact j-cert8Point j).re| ≤ ‖cert8Exact j-cert8Point j‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,← sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact ha.trans he
  have hd : 0 < (cert8Den:ℝ) := Nat.cast_pos.mpr cert8_den_pos
  rw [cert8_reduced_cos,cert8Trig]
  change |cos (j*cert8Theta0)-((cert8Phase j).1:ℝ)/cert8Den| ≤ _
  apply le_of_mul_le_mul_left _ hd
  rw [show ∀ a : ℝ, (cert8Den:ℝ)*|a| = |(cert8Den:ℝ)*a| by intro a;rw [abs_mul,abs_of_pos hd],
    mul_sub,mul_div_cancel₀ _ hd.ne']
  exact hp.trans (by norm_num [cert8Den]; linarith only [hj])

end Selection
