import Triad11Fifth

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F G H : ℝ → ℝ} {x v w : ℝ}

set_option maxHeartbeats 800000 in
theorem triad11_jet_aux (k : ℕ) (hF : 0 < F x) (hG : 0 < G x)
    (h1 : HasDerivAt F (-G x) x) (h2 : HasDerivAt G (-v) x)
    (h3 : HasDerivAt H (-w) x) :
    HasDerivAt (fun z => H z*(F z)^k/(G z)^(k+1))
      ((G x/F x)*(((k+1:ℝ)*(v*F x/(G x)^2)-k)*(H x*(F x)^k/(G x)^(k+1)) -
        w*(F x)^(k+1)/(G x)^(k+2))) x := by
  convert (h3.mul (h1.pow k)).div (h2.pow (k+1)) (pow_pos hG _).ne' using 1
  cases k with
  | zero => norm_num;field_simp;ring
  | succ n =>
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    simp only [pow_succ]
    field_simp
    ring

def triad11Jet (k : ℕ) (J H : ℝ → ℝ) (a : ℝ) :=
  H (-a) * J (-a)^k / (deriv J (-a))^(k+1)
def triad11Q (J : ℝ → ℝ) := triad11Jet 1 J (deriv (deriv J))
def triad11R (J : ℝ → ℝ) := triad11Jet 2 J (triad11J3 J)
def triad11U (J : ℝ → ℝ) := triad11Jet 3 J (triad11J4 J)
def triad11V (J : ℝ → ℝ) := triad11Jet 4 J (triad11J5 J)

variable {n : ℕ} {u c : Fin n → ℝ}

theorem triad11_jet (hp : Law u) (c : Fin n → ℝ) (k : ℕ) {H : ℝ → ℝ}
    (hd : DifferentiableAt ℝ H (-x)) :
    let J := gaussianJ u c
    HasDerivAt (triad11Jet k J H)
      (gaussianM u c x*(((k+1:ℝ)*triad11Q J x-k)*triad11Jet k J H x -
        triad11Jet (k+1) J (deriv H) x)) x := by
  intro J
  let F := fun z => J (-z)
  let A := fun z => deriv J (-z)
  have h1 : HasDerivAt F (-A x) x := by
    simpa only [Function.comp_def,mul_neg_one] using
      ((gaussianJ_differentiable hp c (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)
  have h2 : HasDerivAt A (-deriv (deriv J) (-x)) x := by
    simpa only [Function.comp_def,mul_neg_one] using
      ((gaussianJ_twice hp c (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)
  have h3 : HasDerivAt (fun z => H (-z)) (-deriv H (-x)) x := by
    simpa only [Function.comp_def,mul_neg_one] using
      (hd.hasDerivAt.comp x (hasDerivAt_id' x).neg)
  have hf : 0 < F x := gaussianJ_pos hp c _
  have hg : 0 < A x := gaussianJ_deriv_pos hp c _
  have he : triad11Q J x = deriv (deriv J) (-x)*F x / A x^2 := by
    unfold triad11Q triad11Jet
    rw [pow_one]
  rw [he]
  exact triad11_jet_aux k hf hg h1 h2 h3

end Selection
