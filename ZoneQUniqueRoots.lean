import ZoneQUnique

/-! A sign change in each of 64 ordered disjoint intervals isolates
the unique ordered rule. The polynomial used for the tests is given
as a finite sum with integer coefficients. -/
noncomputable section
open Polynomial Set
namespace Selection

def zoneQRodCoeff (n j : ℕ) : ℝ :=
  (-1:ℝ)^(n-j) * n.choose j * (2*j).descFactorial n

def zoneQRodValue (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), zoneQRodCoeff n j * t^(2*j-n)

theorem zoneQRod_polynomial (n : ℕ) :
    zoneQRod n n =
      ∑ j ∈ Finset.range (n+1), C (zoneQRodCoeff n j) * X^(2*j-n) := by
  have h : ((X - C (-1)) * (X - C 1) : Polynomial ℝ) = X^2 + C (-1) := by
    rw [map_neg,map_one]
    ring
  rw [zoneQRod,h,add_pow,iterate_derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (((X : Polynomial ℝ)^2)^j * C (-1)^(n-j) * (n.choose j : Polynomial ℝ)) =
      C ((-1:ℝ)^(n-j) * ↑(n.choose j)) * X^(2*j) := by
    rw [map_mul,map_pow,map_natCast,← pow_mul]
    ring
  rw [he,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    ← mul_assoc,← map_mul,zoneQRodCoeff]

theorem zoneQRod_value (n : ℕ) (t : ℝ) :
    (zoneQRod n n).eval t = zoneQRodValue n t := by
  simp only [zoneQRod_polynomial,zoneQRodValue,Polynomial.eval_finset_sum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]

theorem zoneQ_ordered_roots {x : Fin 64 → ℝ} (hx : StrictMono x) :
    ZoneRule x ↔ ∀ i, (zoneQRod 64 64).eval (x i) = 0 := by
  have hr {y : Fin 64 → ℝ} (hy : StrictMono y)
      (he : ∀ i, (zoneQRod 64 64).eval (y i) = 0) : ZoneRule y := by
    apply zoneQ_orth_of_integral (by simp)
    exact fun _ hk => zoneQRod_nodal_orth (by norm_num) hy he hk
  refine ⟨?_,hr hx⟩
  intro ho
  obtain ⟨y,hy,_,he⟩ := zoneQRod_nodes 64
  rwa [zoneQ_ordered_unique hx hy ho (hr hy he)]

theorem zoneQ_root_between {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hh : zoneQRodValue n a * zoneQRodValue n b ≤ 0) :
    ∃ t ∈ Icc a b, (zoneQRod n n).eval t = 0 := by
  rw [← zoneQRod_value,← zoneQRod_value] at hh
  have hc := (zoneQRod n n).continuous.continuousOn (s := Icc a b)
  rcases mul_nonpos_iff.mp hh with h|h
  · exact intermediate_value_Icc' hab hc (show (0:ℝ) ∈ _ from ⟨h.2,h.1⟩)
  exact intermediate_value_Icc hab hc (show (0:ℝ) ∈ _ from ⟨h.1,h.2⟩)

theorem zoneQ_isolate {x a b : Fin 64 → ℝ} (hx : StrictMono x) (ho : ZoneRule x)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i < a j)
    (hh : ∀ i, zoneQRodValue 64 (a i) * zoneQRodValue 64 (b i) ≤ 0) :
    ∀ i, x i ∈ Icc (a i) (b i) := by
  choose y hi he using fun i => zoneQ_root_between (hab i) (hh i)
  have hy : StrictMono y := fun i j hij =>
    (hi i).2.trans_lt ((hsep i j hij).trans_le (hi j).1)
  rw [zoneQ_ordered_unique hx hy ho ((zoneQ_ordered_roots hy).mpr he)]
  exact hi

end Selection
