import Cert8Phase
import ZoneCos

/-! Rational initial box for the primitive 1536th root. -/
noncomputable section
open Real
namespace Selection

def cert8Theta (n : ℕ) := π/(3*2^n)

theorem cert8_theta_pos (n : ℕ) :
    0 ≤ cert8Theta n ∧ cert8Theta n ≤ π/2 := by
  unfold cert8Theta
  refine ⟨by positivity,div_le_div_of_nonneg_left pi_pos.le (by norm_num) ?_⟩
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]

theorem cert8_cos_root (n : ℕ) (hn : n ≤ 8) :
    (cert8Root n:ℝ) ≤ cert8Den * cos (cert8Theta n) ∧
    (cert8Den:ℝ) * cos (cert8Theta n) ≤ cert8Root n+1 := by
  induction n with
  | zero => norm_num [cert8Theta,cos_pi_div_three,cert8Root,cert8Den]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    obtain ⟨h1,h2⟩ := cert8_half n hn
    have h1' : 2*(cert8Root (n+1):ℝ)^2 ≤ (cert8Den:ℝ)^2 + cert8Den*(cert8Root n:ℝ) :=
      by exact_mod_cast h1
    have h2' : (cert8Den:ℝ)^2 + cert8Den*((cert8Root n:ℝ)+1) ≤ 2*((cert8Root (n+1):ℝ)+1)^2 :=
      by exact_mod_cast h2
    have he : cos (cert8Theta n) = 2*cos (cert8Theta (n+1))^2-1 := by
      rw [← cos_two_mul]
      congr 1
      rw [cert8Theta,cert8Theta,pow_succ]
      ring
    rw [he] at hl hu
    have hp : 0 ≤ cos (cert8Theta (n+1)) := cos_nonneg_of_mem_Icc
      ⟨by linarith [(cert8_theta_pos (n+1)).1,pi_pos],(cert8_theta_pos (n+1)).2⟩
    have hd : 0 ≤ (cert8Den:ℝ) := Nat.cast_nonneg _
    constructor
    · apply le_of_sq_le_sq _ (mul_nonneg hd hp)
      linarith only [h1',mul_le_mul_of_nonneg_left hl hd]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h2',mul_le_mul_of_nonneg_left hu hd]

def cert8Theta0 := π/768

theorem cert8_initial :
    (cert8A:ℝ) ≤ cert8Den * cos cert8Theta0 ∧
    (cert8Den:ℝ) * cos cert8Theta0 ≤ cert8A+1 ∧
    (cert8Bsin:ℝ) ≤ cert8Den * sin cert8Theta0 ∧
    (cert8Den:ℝ) * sin cert8Theta0 ≤ cert8Bsin+1000 := by
  have h := cert8_cos_root 8 le_rfl
  rw [show cert8Theta 8 = cert8Theta0 by norm_num [cert8Theta,cert8Theta0]] at h
  change (cert8A:ℝ) ≤ _ ∧ _ ≤ (cert8A:ℝ)+1 at h
  have hd := Nat.cast_nonneg (α := ℝ) cert8Den
  have h1 : (cert8Bsin:ℝ)^2 + ((cert8A:ℝ)+1)^2 ≤ (cert8Den:ℝ)^2 :=
    by exact_mod_cast cert8_sine.1
  have h2 : (cert8Den:ℝ)^2 ≤ ((cert8Bsin:ℝ)+1000)^2 + (cert8A:ℝ)^2 :=
    by exact_mod_cast cert8_sine.2
  have hh := congrArg (fun t => (cert8Den:ℝ)^2*t) (sin_sq_add_cos_sq cert8Theta0)
  dsimp only at hh
  have hp : 0 ≤ sin cert8Theta0 :=
    sin_nonneg_of_nonneg_of_le_pi (by unfold cert8Theta0; positivity)
      (by unfold cert8Theta0;linarith only [pi_pos])
  have hq : 0 ≤ (cert8Den:ℝ) * cos cert8Theta0 := (Nat.cast_nonneg cert8A).trans h.1
  refine ⟨h.1,h.2,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hd hp)
    linarith only [h1,hh,pow_le_pow_left₀ hq h.2 2]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h2,hh,pow_le_pow_left₀ (Nat.cast_nonneg _) h.1 2]

end Selection
