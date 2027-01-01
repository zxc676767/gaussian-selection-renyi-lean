import Tri8Taylor

/-! The tensor polynomial computes the second integration exactly.
No quadrature, limits or integration operations occur in tri8Primitive. -/
noncomputable section
open Real Finset Set MeasureTheory
namespace Selection

def tri8Pair (N : ℕ) (x y : ℝ) :=
  ∑ m ∈ range N, ∑ l ∈ range N,
    (x^m/m.factorial) * (y^l/l.factorial/((2*l:ℕ)+1:ℝ)) / ((1+2*m+2*l:ℕ)+1:ℝ)

set_option maxHeartbeats 600000 in
theorem tri8_pair_integral (N : ℕ) (x y : ℝ) :
    (∫ t in (0:ℝ)..1, t*tri8Trunc N (x*t^2)*tri8Poly N (y*t^2)) =
      tri8Pair N x y := by
  let f (m l : ℕ) (t : ℝ) :=
    (x^m/m.factorial * (y^l/l.factorial/((2*l:ℕ)+1:ℝ))) * t^(1+2*m+2*l)
  have hf (m l : ℕ) : Continuous (f m l) := by unfold f; fun_prop
  have he (t : ℝ) :
      t*tri8Trunc N (x*t^2)*tri8Poly N (y*t^2) =
      ∑ m ∈ range N, ∑ l ∈ range N, f m l t := by
    unfold tri8Trunc tri8Poly
    rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl ?_
    intro m _
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl ?_
    intro l _
    unfold f
    rw [pow_add,pow_add,pow_one,pow_mul,pow_mul,mul_pow,mul_pow]
    ring
  simp only [he]
  refine Eq.trans (intervalIntegral.integral_finset_sum (μ := volume) (s := range N)
    (a := 0) (b := 1) (f := fun m t => ∑ l ∈ range N, f m l t)
    (fun m _ => (continuous_finset_sum _ (fun l _ => hf m l)).intervalIntegrable 0 1)) ?_
  unfold tri8Pair
  refine sum_congr rfl ?_
  intro m _
  refine Eq.trans (intervalIntegral.integral_finset_sum (μ := volume) (s := range N)
    (a := 0) (b := 1) (f := f m)
    (fun l _ => (hf m l).intervalIntegrable 0 1)) ?_
  refine sum_congr rfl ?_
  intro l _
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),
    sub_zero]
  ring

def tri8W (N : ℕ) (a b : ℝ) :=
  tri8Trunc N (-(a^2)/4) *
    (1/(4*√π)+(2*b-a)/(4*π*√3)*tri8Poly N (-((2*b-a)^2)/12))

def tri8Primitive (N : ℕ) (a b : ℝ) :=
  1/(4*√π)*tri8Poly N (-(a^2)/4) +
    (2*b-a)/(4*π*√3)*tri8Pair N (-(a^2)/4) (-((2*b-a)^2)/12)

theorem tri8_W_cont (N : ℕ) (a b : ℝ) : Continuous (fun t => tri8W N (a*t) (b*t)) := by
  unfold tri8W tri8Trunc tri8Poly
  fun_prop

theorem tri8_W_primitive (N : ℕ) (a b : ℝ) :
    (∫ t in (0:ℝ)..1, tri8W N (a*t) (b*t)) = tri8Primitive N a b := by
  let x := -(a^2)/4
  let y := -((2*b-a)^2)/12
  let f (t : ℝ) := tri8Trunc N (x*t^2)
  let g (t : ℝ) := t*tri8Trunc N (x*t^2)*tri8Poly N (y*t^2)
  have h (t : ℝ) :
      tri8W N (a*t) (b*t) =
        1/(4*√π)*f t + (2*b-a)/(4*π*√3)*g t := by
    unfold tri8W f g
    rw [show -((a*t)^2)/4 = x*t^2 by unfold x; ring,
      show -((2*(b*t)-a*t)^2)/12 = y*t^2 by unfold y; ring]
    ring
  have hf : Continuous (fun t => 1/(4*√π)*f t) := by unfold f tri8Trunc; fun_prop
  have hg : Continuous (fun t => (2*b-a)/(4*π*√3)*g t) := by
    unfold g tri8Trunc tri8Poly
    fun_prop
  simp only [h]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold f g
  rw [tri8_integral_trunc,tri8_pair_integral]
  rfl

end Selection

