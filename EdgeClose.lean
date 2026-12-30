import EdgeCombine
import EdgeWide
import EdgeMiddle
import EdgeFloor
import EdgeSmoothTight

/-! The singular endpoint branch is impossible, without a pointwise
assumption about the second derivative of the reciprocal score. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η β Λ : ℝ}
  {i j : Fin n} {b p q x y : ℝ}

theorem EdgeData.impossible (d : EdgeData u c i j β p q x y Λ b)
    (hj : gaussianJ u c (-x) = b) : False := by
  rcases d.hsplit with ⟨hm,hq⟩|⟨h16,hx,hv⟩
  case inr => exact d.tail hj h16 hx hv
  obtain ⟨hpS,hsx,hS,hUS,hSU⟩ := d.first
  obtain ⟨W,hw,h1,h2,hyx⟩ := d.params
  have hb : 0 < β := by linarith only [d.hβ]
  have he : Λ*gaussianM u c x*(exp (β*p)-1) = β*x*gaussianM u c x := by
    rw [d.hxΛ]
    ring
  obtain ⟨hV,hyq⟩ := edge_floor d.law d.hy d.hr hS d.hV d.hsq hq.le
  change y*gaussianM u c (x+y) ≤ edgeH q at hV
  have hh : 5*y ≤ edgeH q := by
    linarith only [hV,mul_le_mul_of_nonneg_left d.hV d.hy.le]
  obtain ⟨h1c,h2c⟩ := edge_H_control d.hq.le
  have hpos := gaussianM_pos d.law c x
  have hc (r : ℝ) := edge_mid_cost (r := r) d.hβ d.hβ' d.hq.le hq.le d.hy hpos d.hV d.hΛ d.hyΛ hV
  rcases le_or_gt 0.1 x with hx|hx
  · have hm' : 2 ≤ ((middleLabels (positiveSupport u) i j).card : ℝ) := by exact_mod_cast hm
    have hH : 18 ≤ edgeH q :=
      le_trans (by linarith only [d.hq] : 18 ≤ q+7.51) (le_max_left _ _)
    exact edge_wide hb d.hβ' hx d.hy d.hp (gaussianM_pos d.law c 0) hUS hS d.hU hsx
      he hyx hm' (mul_pos d.hΛ hpos) hH hh d.hg (hc 0.25 h1c) d.ht
  have hy : 3.65 ≤ y := by linarith only [d.hg,hx]
  have hs := edge_mid_uniform d.hβ hq.le d.hx hy hx.le hw h1 h2 d.hU hSU
  have hp : p < 0.3 := by linarith only [hpS,mul_le_mul_of_nonneg_right hs d.hx.le,hx]
  have hm' := edge_smooth_mass_tight d.law d.hi d.hj d.hne d.hb hp (by linarith only [d.hq])
    d.hmid d.h1 d.h2 d.h3 hs
  have hk := edge_smooth_tight d.law d.hb hj hs hm'
  have hd : 1 ≤ Λ*gaussianM u c x := d.hsign.resolve_left (by omega)
  exact edge_mid_contra hx.le hy hs hh hd (hc 0.55 (h2c (hyq hy)))
    (d.cancel (by norm_num : (0:ℝ) ≤ 59) hk)

theorem PriceSolution.edge_exclusion [NeZero n] (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hgap : 2 ≤ (middleLabels (positiveSupport u) i j).card → 3.75 ≤ x+y)
    : ¬ IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u := by
  intro hmin
  have d := hs.edge_data hal ha' hc hT hi hj hm hb hp hq hx hy hc0 hc1 hc2 h1 h2 h3 hM hgap hmin
  apply d.impossible
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hm
  have hk' : k ∈ positiveSupport u := by
    simp only [middleLabels,Finset.mem_erase] at hk
    exact hk.2.2
  have he := hs.mass k (mem_positiveSupport.mp hk')
  rw [d.hmid k hk,h2 k hk] at he
  exact he.symm

end Selection
