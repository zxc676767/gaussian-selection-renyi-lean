import EdgeActual
noncomputable section
open Real
namespace Selection

theorem edge_tail_cost {β q y V Λ S : ℝ} (hβ : 0.1 ≤ β) (hβ' : β ≤ 1/4)
    (hq : 16 ≤ q) (hy : 0 < y) (hS : 0 < S) (hV' : 0 < V)
    (hΛ : 0 < Λ) (hD : 0.9 ≤ Λ*S) (hyL : β*y = Λ*(1-exp (-(β*q))))
    (hV : y*V ≤ 7*q/3 ∨ (20 ≤ q ∧ y*V ≤ 3*q)) :
    50*q^2 ≤ exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) := by
  have hq0 : 0 < q := by linarith
  have hb : 0 < β := by linarith only [hβ]
  have hz := mul_le_mul_of_nonneg_right hβ hq0.le
  have hz' := mul_le_mul_of_nonneg_right hβ' hq0.le
  let z := β*q
  let A := 0.035 * exp z / q
  have hak : A*q = 0.035 * exp z := div_mul_cancel₀ _ hq0.ne'
  have ha : 0 < A := by unfold A; positivity
  have hA : (1+A)*β*y*V ≤ exp (β*q)-1 := by
    rw [mul_assoc, mul_assoc]
    have hv : β*(y*V) ≤ 3/4*q := by
      rcases hV with h|h
      · linarith only [mul_le_mul_of_nonneg_left h hb.le,hz',hq]
      linarith only [mul_le_mul_of_nonneg_left h.2 hb.le,hz']
    have hbnd : A*(β*(y*V)) ≤ 0.02625*exp (β*q) := by
      unfold z at hak
      linarith only [mul_le_mul_of_nonneg_left hv ha.le,hak]
    rcases hV with h|h
    · have hu := profile_single_exp (by linarith : 1.59 ≤ β*q)
      linarith only [hbnd, mul_le_mul_of_nonneg_left h hb.le,hu,hz,hq]
    have hu := edge_exp_second (by linarith [h.1] : 2 ≤ β*q)
    linarith only [hbnd,mul_le_mul_of_nonneg_left h.2 hb.le,hu,hz,h.1]
  have he : exp ((1-β)*q)*A = 0.035 * (exp q / q) := by
    unfold A z
    rw [← mul_div_assoc,mul_left_comm,← exp_add,show (1-β)*q+β*q=q by ring,mul_div_assoc]
  have hL : (1+A)*Λ*V ≤ exp (β*q) := by
    apply le_of_mul_le_mul_left _ (mul_pos hb hy)
    have ht : β*y*exp (β*q) = Λ*(exp (β*q)-1) := by
      rw [hyL,mul_assoc,sub_mul,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hA hΛ.le]
  have hA' : A*(Λ*S) ≤ S*exp (β*q)/V - Λ*S := by
    rw [le_sub_iff_add_le,le_div_iff₀ hV']
    linarith only [mul_le_mul_of_nonneg_left hL hS.le]
  have hlarge : 1600*q^2 ≤ exp q / q := by
    rw [le_div_iff₀ hq0]
    linarith only [edge_exp_tail hq]
  have hmain := mul_le_mul_of_nonneg_left hA' (exp_pos ((1-β)*q)).le
  rw [← mul_assoc,he] at hmain
  linarith only [hmain,mul_le_mul hlarge hD (by norm_num) (by positivity),sq_nonneg q]

theorem edge_tail_contra {x y q S F : ℝ} (hq : 16 ≤ q) (hx : x ≤ 0.1)
    (hy : y^2 ≤ 4*q) (hs : S ≤ 3) (hf : 50*q^2 ≤ F)
    (hu : F ≤ 4/9*(x+2*y)+(4*740/27+1/8+4*S/9)*y^2) : False := by
  linarith only [hq,hx,hy,hf,hu,sq_nonneg (y-1),mul_le_mul_of_nonneg_right hs (sq_nonneg y),
    mul_le_mul_of_nonneg_left hq (show 0 ≤ q by linarith)]

theorem edge_D_lower {D β x p S : ℝ} (hb : 0 < β) (hb' : β ≤ 1/4)
    (hp : 0 < p) (hp' : p ≤ 0.3) (hS : p ≤ S*x)
    (hD : D*(exp (β*p)-1) = β*x*S) : 0.9 ≤ D := by
  have hz := mul_pos hb hp
  have h0 : 0.9 ≤ exp (-(β*p)) := by
    linarith only [add_one_le_exp (-(β*p)),mul_le_mul_of_nonneg_right hb' hp.le,hp']
  apply h0.trans
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (one_lt_exp_iff.mpr hz))
  rw [hD, mul_sub,← exp_add,neg_add_cancel,exp_zero,mul_one]
  linarith only [add_one_le_exp (-(β*p)),mul_le_mul_of_nonneg_left hS hb.le]

end Selection
