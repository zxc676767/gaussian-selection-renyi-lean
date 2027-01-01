import Min12Positive
import Min12Weak

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- Shifting the normalized test by a nonnegative level adds a
nonnegative term to the third weighted derivative. -/
def min12Shift (A B C U V p q w K t : ℝ) :=
  min12Chain A B C U V p q t + K*exp (t*w)

def min12ShiftFirst (A B C U V p q w K t : ℝ) :=
  min12First A B C U V p q t + K*w*exp (t*(w-p))

def min12ShiftSecond (A B C V p q w K t : ℝ) :=
  min12Second A B C V p q t + K*w*(w-p)*exp (t*(w+q))

variable (A B C U V p q w K : ℝ)

theorem min12_shift_first : Min12Weighted (min12Shift A B C U V p q w K)
    (min12ShiftFirst A B C U V p q w K) := by
  intro t
  refine ⟨exp (t*p),exp_pos _,?_⟩
  convert (min12_first_deriv A B C U V p q t).add ((min12_chain_d t w).const_mul K) using 1
  have he : exp (t*p)*exp (t*(w-p)) = exp (t*w) := by rw [←exp_add];congr 1;ring
  unfold min12ShiftFirst
  linear_combination (K*w)*he

theorem min12_shift_second : Min12Weighted (min12ShiftFirst A B C U V p q w K)
    (min12ShiftSecond A B C V p q w K) := by
  intro t
  refine ⟨exp (t*(-(p+q))),exp_pos _,?_⟩
  convert (min12_second_deriv A B C U V p q t).add
    ((min12_chain_d t (w-p)).const_mul (K*w)) using 1
  have he : exp (t*(-(p+q)))*exp (t*(w+q)) = exp (t*(w-p)) := by rw [←exp_add];congr 1;ring
  unfold min12ShiftSecond
  linear_combination (K*w*(w-p))*he

theorem min12_shift_third (t : ℝ) :
    HasDerivAt (min12ShiftSecond A B C V p q w K)
      (exp (t*q)*min12Third A B C p q t + K*w*(w-p)*(exp (t*(w+q))*(w+q))) t :=
  (min12_chain_third A B C V p q t).add
    ((min12_chain_d t (w+q)).const_mul (K*w*(w-p)))

variable {A B C p q w K} {r s t : ℝ}

theorem min12_shift_interval (hp : 0 < p) (hq : 0 < q)
    (hw : p ≤ w) (hK : 0 ≤ K) (hr : 0 < r) (ht : t ∈ Ioo r s)
    (h : ∀ u ∈ Ioo (0:ℝ) s, 0 < min12Third A B C p q u)
    (hr' : min12Shift A B C U V p q w K r ≤ 0)
    (hs' : min12Shift A B C U V p q w K s ≤ 0) :
    min12Shift A B C U V p q w K t < 0 := by
  have hw' := hp.trans_le hw
  have hw'' := sub_nonneg.mpr hw
  refine min12_weighted_strict (min12_shift_first A B C U V p q w K)
    (min12_shift_second A B C U V p q w K)
    (fun u => ⟨_,min12_shift_third A B C V p q w K u,?_⟩)
    hr ht.1 ht.2 ?_ hr' hs'
  · intro hu
    exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) (h u hu)) (by positivity)
  simpa [min12Shift,min12Chain,min12Scale] using hK

end Selection
