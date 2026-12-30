import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Polynomial growth with an explicit global majorant. -/
noncomputable section
open Real Set
namespace Selection

def pg9B (u : ℝ) := max 1 |u|

theorem pg9_one (t : ℝ) : 1 ≤ pg9B t := le_max_left _ _
theorem pg9_abs (t : ℝ) : |t| ≤ pg9B t := le_max_right _ _

def Pg9 (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t, |f t| ≤ C * (pg9B t)^n

namespace Pg9
variable {f g : ℝ → ℝ}

theorem cn (c : ℝ) : Pg9 (fun _ => c) :=
  ⟨continuous_const,0,|c|,abs_nonneg _,fun _ => by simp⟩

theorem arg : Pg9 (fun t => t) :=
  ⟨continuous_id,1,1,zero_le_one,fun t => by simpa using pg9_abs t⟩

theorem mono (hg : Pg9 g) (hf : Continuous f) (h : ∀ t, |f t| ≤ g t) : Pg9 f := by
  obtain ⟨_,n,c,hc,he⟩ := hg
  exact ⟨hf,n,c,hc,fun t => (h t).trans ((le_abs_self _).trans (he t))⟩

theorem add (hf : Pg9 f) (hg : Pg9 g) : Pg9 (fun u => f u + g u) := by
  obtain ⟨h1,n,c,hc,he⟩ := hf
  obtain ⟨h2,m,d,hd,hg⟩ := hg
  refine ⟨h1.add h2,n+m,c+d,add_nonneg hc hd,?_⟩
  intro t
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((he t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (pg9_one t) (by omega)) hc))
    ((hg t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (pg9_one t) (by omega)) hd)))

theorem neg (hf : Pg9 f) : Pg9 (fun u => -f u) := by
  obtain ⟨h1,n,c,hc,he⟩ := hf
  exact ⟨h1.neg,n,c,hc,fun t => by rw [abs_neg];exact he t⟩

theorem sub (hf : Pg9 f) (hg : Pg9 g) : Pg9 (fun u => f u - g u) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Pg9 f) (hg : Pg9 g) : Pg9 (fun u => f u * g u) := by
  obtain ⟨h1,n,c,hc,he⟩ := hf
  obtain ⟨h2,m,d,hd,hg⟩ := hg
  refine ⟨h1.mul h2,n+m,c*d,mul_nonneg hc hd,?_⟩
  intro t
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (he t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (he t))

theorem pow (hf : Pg9 f) (n : ℕ) : Pg9 (fun u => (f u)^n) := by
  induction n with
  | zero => simpa using cn 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem abs (hf : Pg9 f) : Pg9 (fun t => |f t|) := by
  obtain ⟨h1,n,c,hc,he⟩ := hf
  exact ⟨h1.abs,n,c,hc,fun t => by rw [abs_abs];exact he t⟩

end Pg9
end Selection
