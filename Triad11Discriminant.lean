import Triad11Points

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

/-! An order-independent obstruction at a single point. The four numbers
l,C,D,E are the coefficients of the normalized inverse derivatives. -/

def Triad11Cone (l C D E : ℝ) : Prop :=
  -2 < l ∧ l ≤ 5/14 ∧
  (3*l)^2 < 8*C ∧
  (6*C-3*l-6*l^2)^2 < 4*(2+l)*(C-D) ∧
  0 < 2+l+23*C-56*l^2 ∧
  (11*C-3*l-8*D-(10-28*l)*l^2)^2 <
    4*(2+l+23*C-56*l^2)*(C-2*D+E)

def Triad11Signs (J : ℝ → ℝ) (a : ℝ) : Prop :=
  let q := triad11Q J a
  let r := triad11R J a
  let s := triad11U J a
  let t := triad11V J a
  Triad11Cone (1-q) (triad11P3 0 q r) (-triad11P4 0 q r s) (triad11P5 0 q r s t)

theorem triad11_discriminant {a b c : ℝ} (ha : 0 < a) (h : b^2 < 4*a*c) (x : ℝ) :
    0 < a*x^2+b*x+c := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*a by positivity)
  linarith only [h,sq_nonneg (2*a*x+b)]

set_option maxHeartbeats 1600000 in
theorem triad11_expand (β q r s t : ℝ) :
    let l := 1-q
    let C := triad11P3 0 q r
    let D := -triad11P4 0 q r s
    let E := triad11P5 0 q r s t
    triad11P3 β q r = 2*β^2-3*l*β+C ∧
    triad11P4 β q r s = 6*β^3-11*l*β^2+6*C*β-D ∧
    triad11P5 β q r s t = 24*β^4-50*l*β^3+35*C*β^2-10*D*β+E := by
  dsimp only [triad11P5,triad11P4,triad11P3]
  exact ⟨by ring,by ring,by ring⟩

set_option maxHeartbeats 1200000 in
theorem triad11_cone {β d l C D E p g f : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (hd : d ∈ Ioo (0:ℝ) 1) (hc : Triad11Cone l C D E)
    (hp : p = 2*β^2-3*l*β+C) (hg : g = 6*β^3-11*l*β^2+6*C*β-D)
    (hf : f = 24*β^4-50*l*β^3+35*C*β^2-10*D*β+E) :
    0 < (1-β)*(p+2*d*g)+d^2*f := by
  obtain ⟨hl,hm,h0,h1,h2,h3⟩ := hc
  have hp' : 0 < p := by
    linarith only [hp,triad11_discriminant (show (0:ℝ) < 2 by norm_num)
      (show (-(3*l))^2 < 4*2*C by linarith only [h0]) β]
  have hg' : 0 < p+g := by
    linarith only [hp,hg,triad11_discriminant (show 0 < 2+l by linarith only [hl]) h1 β,
      mul_nonneg hb.le (sq_nonneg (β-l))]
  have hf' : 0 < (1-β)*(p+2*g)+f := by
    have h4 := mul_nonneg (show 0 ≤ 10-28*l by linarith only [hm])
      (mul_nonneg hb.le (sq_nonneg (β-l)))
    rw [hp,hg,hf]
    linarith only [triad11_discriminant h2 h3 β,h4,pow_pos hb 4]
  have h4 := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg (sq_nonneg (1-d)) hp'.le)
  have h5 := mul_nonneg (sub_nonneg.mpr hu)
    (mul_nonneg (mul_pos hd.1 (sub_pos.mpr hd.2)).le hg'.le)
  linarith only [h4,h5,mul_pos (pow_pos hd.1 2) hf']

theorem triad11_sign_failure {J : ℝ → ℝ} {β a : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (h : Triad11Fail β J a) : ¬Triad11Signs J a := by
  intro hc
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨hp,hg,hf⟩ := triad11_expand β (triad11Q J a) (triad11R J a)
    (triad11U J a) (triad11V J a)
  exact he.not_lt (triad11_cone hb hu hd hc hp hg hf)

theorem gaussian_triad11_defect {n : ℕ} [NeZero n] {u : Fin n → ℝ} {α h : ℝ}
    (ha : 1 < α) (hu : α ≤ 2) (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ c, PriceSolution α h u c ∧ ∃ i j k, 0 < u j ∧ u j < u k ∧ u k < u i ∧
      (∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k) ∧
      (∀ l, 0 < u l → c l ∈ Icc (c j) 0) ∧
      ∃ a ∈ Icc (0:ℝ) (-c j), ¬Triad11Signs (gaussianJ u c) a := by
  obtain ⟨c,hs,i,j,k,hj,hjk,hki,hmid,hv,_,a,ha',hf⟩ :=
    gaussian_triad11_points ha hp he hm h3
  exact ⟨c,hs,i,j,k,hj,hjk,hki,hmid,hv,a,ha',
    triad11_sign_failure (sub_pos.mpr ha) (by linarith only [hu]) hf⟩

end Selection
