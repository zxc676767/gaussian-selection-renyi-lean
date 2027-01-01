import Min12Markov
import Min12Interpolation

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

def min12Chain (A B C U V p q t : ℝ) :=
  min12Scale A B C U V (exp (t*p)) (exp (t*(-q))) t

def min12First (A B C U V p q t : ℝ) :=
  (A*(1+t*p)-U*p) + exp (t*(-(p+q))) * (B*(1-t*q)-V*q) + C*exp (t*(-p))

def min12Second (A B C V p q t : ℝ) :=
  A*p*exp (t*(p+q)) - B*q - (p+q)*(B*(1-t*q)-V*q) - p*C*exp (t*q)

def min12Third (A B C p q t : ℝ) :=
  A*exp (t*p)*p*(p+q) + B*exp (t*(-q))*q*(p+q) - C*p*q

variable (A B C U V p q : ℝ)

theorem min12_chain_d (t r : ℝ) :
    HasDerivAt (fun u => exp (u*r)) (exp (t*r)*r) t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const r).exp

theorem min12_first_deriv (t : ℝ) :
    HasDerivAt (min12Chain A B C U V p q) (exp (t*p)*min12First A B C U V p q t) t := by
  have h₁ := min12_chain_d t p
  have h₂ := min12_chain_d t (-q)
  convert (((hasDerivAt_id' t).mul (((h₁.const_mul A).add
    (h₂.const_mul B)).add_const C)).sub
    ((h₁.sub_const 1).const_mul U)).sub ((h₂.const_sub 1).const_mul V) using 1
  have he : exp (t*p)*exp (t*(-(p+q))) = exp (t*(-q)) := by rw [←exp_add]; congr 1;ring
  have he' : exp (t*p)*exp (t*(-p)) = 1 := by
    rw [←exp_add,show t*p+t*(-p)=0 by ring,exp_zero]
  unfold min12First
  linear_combination (B*(1-t*q)-V*q)*he+C*he'

theorem min12_second_deriv (t : ℝ) :
    HasDerivAt (min12First A B C U V p q)
      (exp (t*(-(p+q)))*min12Second A B C V p q t) t := by
  have h₁ := (((hasDerivAt_id' t).mul_const p).const_add 1).const_mul A
  have h₂ := (((hasDerivAt_id' t).mul_const q).const_sub 1).const_mul B
  convert ((h₁.sub_const (U*p)).add ((min12_chain_d t (-(p+q))).mul
    (h₂.sub_const (V*q)))).add ((min12_chain_d t (-p)).const_mul C) using 1
  have he : exp (t*(-(p+q)))*exp (t*(p+q)) = 1 := by
    rw [←exp_add,show t*(-(p+q))+t*(p+q)=0 by ring,exp_zero]
  have he' : exp (t*(-(p+q)))*exp (t*q) = exp (t*(-p)) := by rw [←exp_add];congr 1;ring
  unfold min12Second
  linear_combination (A*p)*he-(p*C)*he'

theorem min12_chain_third (t : ℝ) :
    HasDerivAt (min12Second A B C V p q) (exp (t*q) * min12Third A B C p q t) t := by
  have h₂ := (((hasDerivAt_id' t).mul_const q).const_sub 1).const_mul B
  convert ((((min12_chain_d t (p+q)).const_mul (A*p)).sub_const (B*q)).sub
    ((h₂.sub_const (V*q)).const_mul (p+q))).sub
    ((min12_chain_d t q).const_mul (p*C)) using 1
  have he : exp (t*q)*exp (t*p) = exp (t*(p+q)) := by rw [←exp_add];congr 1;ring
  have he' : exp (t*q)*exp (t*(-q)) = 1 := by
    rw [←exp_add,show t*q+t*(-q)=0 by ring,exp_zero]
  unfold min12Third
  linear_combination (A*p*(p+q))*he+(B*q*(p+q))*he'

theorem min12_chain_first : Min12Weighted (min12Chain A B C U V p q)
    (min12First A B C U V p q) :=
  fun t => ⟨_,exp_pos _,min12_first_deriv A B C U V p q t⟩

theorem min12_chain_second : Min12Weighted (min12First A B C U V p q)
    (min12Second A B C V p q) :=
  fun t => ⟨_,exp_pos _,min12_second_deriv A B C U V p q t⟩

end Selection
