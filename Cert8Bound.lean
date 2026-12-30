import Cert8Lift
import Cert8Digits

/-! Uniform coefficient budget for a complete integer row. -/
noncomputable section
open Polynomial
namespace Selection

theorem cert8_budget {a b : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    {xs : List ℤ} (hw : ∀ x ∈ xs, |x| ≤ 10^32) :
    let p := cert8Lift (cert8Lin 2 2) (cert8Lin a b) xs
    let d := (16:ℤ)^xs.length
    cert8Bound p.1 (10^32*d) ∧ cert8Bound p.2.1 d ∧ cert8Bound p.2.2 (4*d) := by
  have h2 : |(2:ℤ)| ≤ 2 := by norm_num
  induction xs with
  | nil =>
    have h : cert8Bound 1 1 := by
      intro i
      rw [coeff_one]
      split <;> norm_num
    simp only [cert8Lift,List.length_nil,pow_zero,mul_one]
    refine ⟨fun i => by simp,h,?_⟩
    simpa only [mul_one] using h.lin ha hb
  | cons x xs ih =>
    obtain ⟨h1,h2',h3⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have hd : (0:ℤ) ≤ 16^xs.length := pow_nonneg (by norm_num) _
    simp only [cert8Lift,List.length_cons,pow_succ]
    refine ⟨(h1.lin h2 h2).add (h2'.mul (hw x (List.mem_cons_self ..))) ?_,
      fun j => (h3 j).trans ?_,?_⟩
    · linarith only [hd]
    · linarith only [hd]
    rw [mul_assoc,pow_zero,one_mul,mul_assoc (cert8Lin 2 2)]
    exact ((h3.lin ha hb).mul h2).sub ((h2'.lin h2 h2).lin h2 h2) (by linarith only [hd])

set_option exponentiation.threshold 1024 in
theorem cert8_coeff {a b : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    {xs : List ℤ} (hn : xs.length = 88) (hw : ∀ x ∈ xs, |x| ≤ 10^32)
    (ht : cert8Direct a b xs = true) (i : ℕ) :
    0 ≤ (cert8Lift (cert8Lin 2 2) (cert8Lin a b) xs).1.coeff i := by
  let P := cert8Lift (cert8Lin 2 2) (cert8Lin a b) xs
  have he : P.1.eval (cert8B:ℤ) =
      (cert8Step (2*(1+(cert8B:ℤ))) (a+b*(cert8B:ℤ)) xs).1 := by
    have e := congrArg Prod.fst (cert8_eval (cert8Lin 2 2) (cert8Lin a b) (cert8B:ℤ) xs)
    simp only [cert8Lin,eval_add,eval_mul,eval_C,eval_X] at e
    rw [show (2:ℤ)*(1+cert8B) = 2+2*cert8B by ring]
    exact e
  simp only [cert8Direct, Bool.and_eq_true,decide_eq_true_eq,← he] at ht
  exact cert8_signs ht.1 ht.2 (fun j => ((cert8_budget ha hb hw).1 j).trans
    (by rw [hn]; norm_num)) i

theorem cert8_eval_pos {a b : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    {xs : List ℤ} (hn : xs.length = 88) (hw : ∀ x ∈ xs, |x| ≤ 10^32)
    (ht : cert8Direct a b xs = true) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (cert8Lift (cert8Lin 2 2) (cert8Lin a b) xs).1.eval₂ (Int.castRingHom ℝ) z := by
  rw [eval₂_eq_sum]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (show (0:ℝ) ≤ (Int.castRingHom ℝ) _ from Int.cast_nonneg.mpr
    (cert8_coeff ha hb hn hw ht i)) (pow_nonneg hz i)

end Selection
