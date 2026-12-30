import ZoneQUniqueWeight

/-! The derivative of (t+1)(t-x_i)Q_i(t)^2 has degree at most 127,
where Q_i is the divided difference at a node. Quadrature of that
derivative gives the diagonal formula for the Gaussian weight. -/
noncomputable section
open Polynomial
namespace Selection

theorem zoneQRod_one (n : ℕ) : (zoneQRod n n).eval 1 = 2^n * n.factorial := by
  rw [zoneQRod,mul_pow,iterate_derivative_mul,Polynomial.eval_finset_sum,
    Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · rw [Nat.choose_self,one_smul,Nat.sub_self,Function.iterate_zero_apply,
      iterate_derivative_X_sub_pow_self,Polynomial.eval_mul,Polynomial.eval_natCast,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    norm_num
  intro k hk hn
  have h : n-k ≠ 0 := by have := Finset.mem_range.mp hk; omega
  rw [Polynomial.eval_smul,Polynomial.eval_mul,iterate_derivative_X_sub_pow n k,
    Polynomial.eval_smul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,sub_self,zero_pow h,smul_zero,mul_zero,smul_zero]

def zoneQBoundary (a : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  (X + C 1) * (X - C a) * Q^2

theorem zoneQBoundary_degree (a : ℝ) {Q : Polynomial ℝ} (hd : Q.natDegree ≤ 63) :
    (zoneQBoundary a Q).derivative.natDegree ≤ 127 := by
  have hf : ((X + C 1) * (X - C a) : Polynomial ℝ).natDegree ≤ 2 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_add_C,natDegree_X_sub_C]
  have hg : (zoneQBoundary a Q).natDegree ≤ 128 := by
    unfold zoneQBoundary
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    omega
  exact (natDegree_derivative_le _).trans (by omega)

theorem zoneQBoundary_eval (a : ℝ) (Q : Polynomial ℝ) :
    (zoneQBoundary a Q).derivative.eval a = (a+1)*(Q.eval a)^2 := by
  rw [zoneQBoundary,derivative_mul,derivative_mul,derivative_X_add_C,
    derivative_X_sub_C,derivative_sq]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  ring

theorem zoneQBoundary_vanish (a t : ℝ) {Q : Polynomial ℝ} (ht : Q.eval t = 0) :
    (zoneQBoundary a Q).derivative.eval t = 0 := by
  rw [zoneQBoundary,derivative_mul,derivative_sq]
  simp [ht]

theorem zoneQ_boundary_rule {w x : Fin 64 → ℝ} (h : ZoneQBase w x)
    (i : Fin 64) {Q : Polynomial ℝ} (hd : Q.natDegree ≤ 63)
    (hz : ∀ j, j ≠ i → Q.eval (x j) = 0) :
    w i * ((x i+1)*(Q.eval (x i))^2) = 2*(1-x i)*(Q.eval 1)^2 := by
  let F := zoneQBoundary (x i) Q
  have he := h.2.2 F.derivative (zoneQBoundary_degree _ hd)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => F.hasDerivAt t)
    (F.derivative.continuous.intervalIntegrable _ _),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at he
  · unfold F at he
    rw [zoneQBoundary_eval] at he
    rw [he]
    simp only [zoneQBoundary,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    ring
  intro j _ hj
  unfold F
  rw [zoneQBoundary_vanish _ _ (hz j hj),mul_zero]

theorem zoneQ_diag_identity {x : Fin 64 → ℝ} (hx : StrictMono x) (ho : ZoneRule x)
    (i : Fin 64) :
    zoneQWeight (-1) 1 x i * (1-(x i)^2) * (zoneQRodDiag 64 (x i))^2 =
      2 * ((2:ℝ)^64 * (64:ℕ).factorial)^2 := by
  let Q := zoneQRodDiv 64 (x i)
  have hd : Q.natDegree ≤ 63 := by
    unfold Q
    rw [zoneQRodDiv_node hx ho]
    exact (natDegree_C_mul_le _ _).trans (zoneQBasis_degree x i)
  have hz (j : Fin 64) (hj : j ≠ i) : Q.eval (x j) = 0 := by
    unfold Q
    rw [zoneQRodDiv_node hx ho,Polynomial.eval_mul,zoneQBasis_vanish x hj,mul_zero]
  have hp : Q.eval 1 * (1-x i) = (2:ℝ)^64 * (64:ℕ).factorial := by
    have he := congrArg (Polynomial.eval 1) (zoneQRodDiv_mul 64 (x i))
    rw [← zoneQRod_value,(zoneQ_ordered_roots hx).mp ho i,map_zero,sub_zero,
      Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      zoneQRod_one] at he
    exact he
  have he := zoneQ_boundary_rule (zoneQ_gauss ho) i hd hz
  rw [← hp,← zoneQRodDiv_eval]
  change zoneQWeight (-1) 1 x i * (1-(x i)^2) * (Q.eval (x i))^2 = _
  linear_combination (1-x i) * he

end Selection
