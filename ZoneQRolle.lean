import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Choose

/-! Repeated Rolle interlacing for the derivatives in Rodrigues' formula.
The two outer markers in a chain need not be roots of the final polynomial. -/
noncomputable section
open Polynomial Set
namespace Selection

def ZoneQChain (n : ℕ) (P : Polynomial ℝ) : Prop :=
  ∃ x : ℕ → ℝ, x 0 = -1 ∧ x (n+1) = 1 ∧
    (∀ i j : ℕ, i < j → j ≤ n+1 → x i < x j) ∧
    (∀ i, 0 < i → i ≤ n → P.eval (x i) = 0)

theorem zoneQ_chain_step {n : ℕ} {P : Polynomial ℝ} (h : ZoneQChain n P)
    (ha : P.eval (-1) = 0) (hb : P.eval 1 = 0) : ZoneQChain (n+1) P.derivative := by
  obtain ⟨x,h0,h1,hx,hp⟩ := h
  have hz (i : ℕ) (hi : i ≤ n+1) : P.eval (x i) = 0 := by
    by_cases h : i = 0
    · rwa [h,h0]
    by_cases h' : i = n+1
    · rwa [h',h1]
    exact hp i (by omega) (by omega)
  have hr (i : ℕ) (hi : i ≤ n) :
      ∃ z ∈ Ioo (x i) (x (i+1)), P.derivative.eval z = 0 :=
    exists_hasDerivAt_eq_zero (hx i (i+1) (by omega) (by omega))
      P.differentiable.continuous.continuousOn
      ((hz i (by omega)).trans (hz (i+1) (by omega)).symm) (fun t _ => P.hasDerivAt t)
  choose! z hm he using hr
  let y : ℕ → ℝ := fun i => if i = 0 then -1 else if i = n+2 then 1 else z (i-1)
  have hm' (i : ℕ) (hi : 0 < i) (hj : i ≤ n+1) : y i = z (i-1) := by
    simp only [y,if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ n+2)]
  have hu (i : ℕ) (hi : 0 < i) (hj : i ≤ n+1) : y i < x i := by
    rw [hm' i hi hj]
    have h := (hm (i-1) (by omega)).2
    rwa [Nat.sub_add_cancel hi] at h
  have hl (i : ℕ) (hi : 0 < i) (hj : i ≤ n+1) : x (i-1) < y i := by
    rw [hm' i hi hj]
    exact (hm (i-1) (by omega)).1
  have hy0 : y 0 = -1 := by simp [y]
  have hy1 : y (n+2) = 1 := by simp [y]
  refine ⟨y,hy0,hy1,?_,?_⟩
  · intro i j hij hj
    by_cases hi : i = 0
    · rw [hi,hy0,← h0]
      by_cases hj' : j = n+2
      · rw [hj',hy1,← h1]
        exact hx _ _ (by omega) le_rfl
      have hle : x 0 ≤ x (j-1) := by
        rcases Nat.eq_zero_or_pos (j-1) with h|h
        · rw [h]
        exact (hx _ _ h (by omega)).le
      exact hle.trans_lt (hl j (by omega) (by omega))
    apply (hu i (by omega) (by omega)).trans_le
    by_cases hj' : j = n+2
    · rw [hj',hy1,← h1]
      rcases lt_or_eq_of_le (by omega : i ≤ n+1) with h|h
      · exact (hx _ _ h le_rfl).le
      rw [h]
    have hle : x i ≤ x (j-1) := by
      rcases lt_or_eq_of_le (by omega : i ≤ j-1) with h|h
      · exact (hx _ _ h (by omega)).le
      rw [h]
    exact hle.trans (hl j (by omega) (by omega)).le
  · intro i hi hj
    rw [hm' i hi hj]
    exact he _ (by omega)

def zoneQRod (n k : ℕ) : Polynomial ℝ :=
  derivative^[k] (((X - C (-1)) * (X - C 1) : Polynomial ℝ)^n)

theorem zoneQRod_succ (n k : ℕ) : zoneQRod n (k+1) = (zoneQRod n k).derivative := by
  unfold zoneQRod
  rw [Function.iterate_succ_apply']

theorem zoneQRod_end {n k : ℕ} (hk : k < n) :
    (zoneQRod n k).eval (-1) = 0 ∧ (zoneQRod n k).eval 1 = 0 := by
  let P : Polynomial ℝ := (X - C (-1)) * (X - C 1)
  obtain ⟨Q,hQ⟩ := pow_sub_dvd_iterate_derivative_pow P n k
  have h : zoneQRod n k = P^(n-k) * Q := hQ
  rw [h]
  simp [P,zero_pow (by omega : n-k ≠ 0)]

theorem zoneQRod_degree {n k : ℕ} (hk : k ≤ n) :
    (zoneQRod n k).natDegree = 2*n-k := by
  induction k with
  | zero =>
    unfold zoneQRod
    rw [Function.iterate_zero_apply,natDegree_pow,natDegree_mul
      (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
    omega
  | succ k ih =>
    have h := ih (by omega)
    rw [zoneQRod_succ]
    apply natDegree_eq_of_degree_eq_some
    rw [degree_derivative_eq _ (by omega),h]
    rw [Nat.sub_sub]

theorem zoneQRod_chain {n k : ℕ} (hk : k ≤ n) : ZoneQChain k (zoneQRod n k) := by
  induction k with
  | zero =>
    refine ⟨fun i => if i = 0 then -1 else 1,by simp,by simp,?_,?_⟩
    · intro i j hi hj
      have hi' : i = 0 := by omega
      have hj' : j = 1 := by omega
      simp [hi',hj']
    intro i hi hj
    omega
  | succ k ih =>
    obtain ⟨ha,hb⟩ := zoneQRod_end hk
    rw [zoneQRod_succ]
    exact zoneQ_chain_step (ih (by omega)) ha hb

theorem zoneQRod_nodes (n : ℕ) : ∃ x : Fin n → ℝ, StrictMono x ∧
    (∀ i, x i ∈ Ioo (-1:ℝ) 1) ∧ (∀ i, (zoneQRod n n).eval (x i) = 0) := by
  obtain ⟨x,ha,hb,hm,hp⟩ := zoneQRod_chain (le_refl n)
  refine ⟨fun i => x (i.val+1),?_,?_,?_⟩
  · intro i j hij
    exact hm _ _ (Nat.succ_lt_succ hij) (by omega)
  · intro i
    rw [Set.mem_Ioo,← ha,← hb]
    exact ⟨hm _ _ (by omega) (by omega),hm _ _ (by omega) le_rfl⟩
  · intro i
    exact hp _ (by omega) (by omega)

end Selection
