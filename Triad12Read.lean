import Triad12Moments

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 750000 in
theorem triad12_clear {P M D A B C l r : ℝ} (hp : 0 < P) (hm : 0 < M)
    (ha : P ≤ A) (hb : B ≤ M*P) (hc : (M^2-D)*P ≤ C)
    (hl : 0 < l) (hr : 0 < r) (hh : 0 < 26*l-67500) (hb' : 0 < B) (hc' : 0 < C)
    (h1 : A*r ≤ 10^4*B) (h2 : 25*l*C*A ≤ (26*l-67500)*B^2) :
    r/10^4 ≤ M ∧ 0.27 ≤ l/10^4 * (D/M^2+0.04) := by
  have hq : (M^2-D)*P*P ≤ C*A :=
    (mul_le_mul_of_nonneg_right hc hp.le).trans (mul_le_mul_of_nonneg_left ha hc'.le)
  have h3 : 25*l*(M^2-D) ≤ (26*l-67500)*M^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [h2,mul_le_mul_of_nonneg_left hq (show 0 ≤ 25*l by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb'.le hb 2) hh.le]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h1,hb,mul_le_mul_of_nonneg_right ha hr.le]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ (sq_pos_of_pos hm).ne']
  linarith only [h3]

def Triad12Hit (l r : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ r ≤ triad12M s ∧ triad12M s ≤ 5 ∧
    0.27 ≤ l * (deriv triad12M s/(triad12M s)^2+0.04)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem Triad12Node.read {x l r : ℤ} (h : Triad12Node x l r) :
    Triad12Hit (l/10^4) (r/10^4) := by
  obtain ⟨hx,hcheck⟩ := h
  have hx' : (0:ℝ) ≤ (x:ℝ)/1000 := div_nonneg (Int.cast_nonneg.mpr hx) (by norm_num)
  let A := triad12Sum x 16
  let s := (x:ℝ)/1000
  let P := triad12P s
  let M := triad12M s
  let D := deriv triad12M s
  have hp : 0 < P := triad12_p_pos _
  have hm : 0 < M := triad12_m_pos _
  obtain ⟨ha,hb,hc⟩ := triad12_inputs hx
  change Triad12In A.1 P at ha
  change Triad12In A.2.1 (M*P) at hb
  change Triad12In A.2.2 ((M^2-D)*P) at hc
  change Triad12Check A l r at hcheck
  obtain ⟨hl,hr,hh,hb',hc',h1,h2,h3⟩ := hcheck
  have H := triad12_clear (P := P*10^100) (M := M) (D := D)
    (l := (l:ℝ)) (r := (r:ℝ)) (A := (A.1.2:ℝ)+10^82)
    (B := (A.2.1.1:ℝ)-10^82) (C := (A.2.2.2:ℝ)+10^82)
    (by positivity) hm ha.2 (by rw [← mul_assoc]; exact hb.1)
    (by rw [← mul_assoc]; exact hc.2)
    (by exact_mod_cast hl) (by exact_mod_cast hr) (by exact_mod_cast hh)
    (by exact_mod_cast hb') (by exact_mod_cast hc') (by exact_mod_cast h1)
    (by exact_mod_cast h3)
  have hh2 : (A.2.1.2:ℝ)+10^82 ≤ 5*((A.1.1:ℝ)-10^82) := by exact_mod_cast h2
  refine ⟨s,hx',H.1,?_,H.2⟩
  change M ≤ 5
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh2,ha.1,hb.2]

end Selection
