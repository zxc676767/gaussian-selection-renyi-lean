import Run18ScaleJetMul

/-! The same derivative estimates hold for arbitrary finite powers and products of the three shifted factors. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {f g : ℝ → ℝ → ℝ} {A B : ℝ}

theorem scalejet18_pow (hf : ScaleJet18 f A) (k : ℕ) :
    ∃ M, ScaleJet18 (fun t d => f t d ^ k) M := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    simpa only [pow_zero] using scalejet18_const (fun _ => 1) (fun _ => by simp)
  | succ k ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨M+A+2*M*A,?_⟩
    simpa only [pow_succ] using scalejet18_mul hM hf

theorem scalejet18_result {q : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : ScaleJet18 f A) (hg : ScaleJet18 g B) (hq : ScaleJet18 q C) (k l m : ℕ) :
    ∃ M, ScaleJet18 (fun t d => f t d ^ k * g t d ^ l * q t d ^ m) M := by
  obtain ⟨_,hf'⟩ := scalejet18_pow hf k
  obtain ⟨_,hg'⟩ := scalejet18_pow hg l
  obtain ⟨_,hq'⟩ := scalejet18_pow hq m
  exact ⟨_,scalejet18_mul (scalejet18_mul hf' hg') hq'⟩

end Selection
