import ZoneClear
import ZoneBernstein

/-! Propagate absolute errors from the five unnormalised moments.
Both the approximate and the true values are enclosed, so products
require only a two-term difference estimate. -/
noncomputable section
open Real
namespace Selection

def ZoneQBox (a b A E : ℝ) : Prop := |a| ≤ A ∧ |b| ≤ A ∧ |a-b| ≤ E

variable {a b c d A B E H : ℝ}

theorem zoneQ_add (h : ZoneQBox a b A E) (k : ZoneQBox c d B H) :
    ZoneQBox (a+c) (b+d) (A+B) (E+H) := by
  refine ⟨(abs_add _ _).trans (add_le_add h.1 k.1),
    (abs_add _ _).trans (add_le_add h.2.1 k.2.1),?_⟩
  rw [show a+c-(b+d)=a-b+(c-d) by ring]
  exact (abs_add _ _).trans (add_le_add h.2.2 k.2.2)

theorem zoneQ_sub (h : ZoneQBox a b A E) (k : ZoneQBox c d B H) :
    ZoneQBox (a-c) (b-d) (A+B) (E+H) := by
  have hneg : ZoneQBox (-c) (-d) B H := by
    simp only [ZoneQBox,abs_neg,show -c - -d = -(c-d) by ring]
    exact k
  simpa only [sub_eq_add_neg] using zoneQ_add h hneg

theorem zoneQ_mul (h : ZoneQBox a b A E) (k : ZoneQBox c d B H) :
    ZoneQBox (a*c) (b*d) (A*B) (A*H+B*E) := by
  have ha := (abs_nonneg _).trans h.1
  have hb := (abs_nonneg _).trans k.1
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul h.1 k.1 (abs_nonneg _) ha
  · rw [abs_mul]
    exact mul_le_mul h.2.1 k.2.1 (abs_nonneg _) ha
  rw [show a*c-b*d = a*(c-d)+d*(a-b) by ring]
  apply (abs_add _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.1 k.2.2 (abs_nonneg _) ha)
    (mul_le_mul k.2.1 h.2.2 (abs_nonneg _) hb)

theorem zoneQ_scale (hc : |c| ≤ B) (h : ZoneQBox a b A E) :
    ZoneQBox (c*a) (c*b) (B*A) (B*E) := by
  have hh : ZoneQBox c c B 0 := ⟨hc,hc,by simp⟩
  simpa only [mul_zero,add_zero] using zoneQ_mul hh h

theorem zoneQ_sq (h : ZoneQBox a b A E) :
    ZoneQBox (a^2) (b^2) (A*A) (A*E+A*E) := by
  simpa only [sq] using zoneQ_mul h h

theorem zoneQ_one (hb : |b| ≤ 100) (h : |a-b| ≤ 1/10^50) :
    ZoneQBox a b 101 (1/10^50) := by
  have hc := abs_sub_le a b 0
  rw [sub_zero,sub_zero] at hc
  exact ⟨by linarith only [hc,h,hb],by linarith only [hb],h⟩

theorem zoneQ_weight {y : ℝ} (hy : |y| ≤ 3) :
    |zoneWeight y| ≤ 1 ∧ |0.091*y| ≤ 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h
  unfold zoneWeight
  rw [abs_le,abs_le]
  constructor
  · constructor <;> linarith only [h,sq_nonneg y]
  constructor <;> linarith only [(abs_le.mp hy).1,(abs_le.mp hy).2]

theorem zoneQ_exp {y : ℝ} (hy : |y| ≤ 3) (h : ZoneQBox a b A E)
    (he : E ≤ 3*10^4*101^2*(1/10^50)) :
    |exp (-10*y)*a - exp (-10*y)*b| < 1/10^27 := by
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  have ht := mul_le_mul (exp_le_exp.mpr (show -10*y ≤ 30 by linarith only [(abs_le.mp hy).1]))
    (h.2.2.trans he) (abs_nonneg _) (exp_pos _).le
  exact ht.trans_lt ((show exp 30*(3*10^4*101^2*(1/10^50)) =
    3*10^4*101^2*exp 30*(1/10^50) by ring).trans_lt zone_node_scale)

theorem zoneQ_scalar {y u q A B C F M A' B' C' F' M' : ℝ} (hy : |y| ≤ 3)
    (hu : |u| ≤ 8) (hq : |q| ≤ 65)
    (ha : ZoneQBox A A' 101 (1/10^50)) (hb : ZoneQBox B B' 101 (1/10^50))
    (hc : ZoneQBox C C' 101 (1/10^50)) (hf : ZoneQBox F F' 101 (1/10^50))
    (hm : ZoneQBox M M' 101 (1/10^50)) :
    |zoneScalar y (B-u*A) (C-q*A) u q F M -
      zoneScalar y (B'-u*A') (C'-q*A') u q F' M'| < 1/10^27 := by
  obtain ⟨hw,ht⟩ := zoneQ_weight hy
  have hd := zoneQ_sub hb (zoneQ_scale hu ha)
  have hr := zoneQ_sub hc (zoneQ_scale hq ha)
  have hs := zoneQ_sub hm (zoneQ_scale hu hf)
  have h1 := zoneQ_mul (zoneQ_mul hr hs) hf
  have h2 := zoneQ_mul hd (zoneQ_sub (zoneQ_scale hq (zoneQ_sq hf))
    (zoneQ_scale (show |(0.77:ℝ)| ≤ 1 by rw [abs_le];constructor <;> norm_num) (zoneQ_sq hm)))
  have h3 := zoneQ_mul (zoneQ_mul (zoneQ_scale ht hm) hf) hd
  exact zoneQ_exp hy (zoneQ_add (zoneQ_scale hw (zoneQ_add h1 h2)) h3) (by norm_num)

theorem zoneQ_last {y F M F' M' : ℝ} (hy : |y| ≤ 3)
    (hf : ZoneQBox F F' 101 (1/10^50)) (hm : ZoneQBox M M' 101 (1/10^50)) :
    |zoneLastScalar y F M - zoneLastScalar y F' M'| < 1/10^27 := by
  obtain ⟨hw,ht⟩ := zoneQ_weight hy
  have h1 := zoneQ_sub (zoneQ_scale (show |(0.23:ℝ)| ≤ 1 by rw [abs_le];constructor <;> norm_num)
    (zoneQ_sq hm))
    (zoneQ_sq hf)
  have h2 := zoneQ_mul (zoneQ_scale ht hm) hf
  exact zoneQ_exp hy (zoneQ_add (zoneQ_scale hw h1) h2) (by norm_num)

end Selection
