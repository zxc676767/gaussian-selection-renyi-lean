import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

noncomputable section
open Set
namespace SharpGap

theorem rise_witness {f g w : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t, HasDerivAt f (w t * g t) t) (hw : ∀ t, 0 < w t)
    (hab : a < b) (hf : f a < f b) :
    ∃ c ∈ Ioo a b, 0 < g c := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (fun t => w t * g t) hab
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  exact ⟨c,hc,pos_of_mul_pos_right (he.symm.trans_gt
    (div_pos (sub_pos.mpr hf) (sub_pos.mpr hab))) (hw c).le⟩

theorem fall_witness {f g w : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t, HasDerivAt f (w t * g t) t) (hw : ∀ t, 0 < w t)
    (hab : a < b) (hf : f b < f a) :
    ∃ c ∈ Ioo a b, g c < 0 := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (fun t => w t * g t) hab
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  exact ⟨c,hc,neg_of_mul_neg_right (he.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr hf) (sub_pos.mpr hab))) (hw c).le⟩

theorem turn_bound {F G H P w s : ℝ → ℝ} {D : ℝ}
    (hf : ∀ x, HasDerivAt F (w x * G x) x)
    (hg : ∀ x, HasDerivAt G (w x * H x) x)
    (hh : ∀ x, HasDerivAt H (s x * P x) x)
    (hw : ∀ x, 0 < w x) (hs : ∀ x, 0 < s x)
    (hp : ∀ x y : ℝ, 0 < x → x < y → 0 < P x → 0 ≤ P y)
    (ha : 0 ≤ F 0) (hb : 0 ≤ F D) (hc : G 0 = 0) (hd : G D ≤ 0)
    {x : ℝ} (hx : 0 ≤ x) (hD : x ≤ D) : 0 ≤ F x := by
  by_contra! hn
  obtain ⟨a,⟨a0,ax⟩,h1⟩ := fall_witness hf hw
    (hx.lt_of_ne (by intro he; rw [← he] at hn; linarith)) (hn.trans_le ha)
  obtain ⟨b,⟨bx,bD⟩,h2⟩ := rise_witness hf hw
    (hD.lt_of_ne (by intro he; rw [he] at hn; linarith)) (hn.trans_le hb)
  obtain ⟨u,⟨u0,ua⟩,hu⟩ := fall_witness hg hw a0 (by linarith)
  obtain ⟨v,⟨va,vb⟩,hv⟩ := rise_witness hg hw (ax.trans bx) (h1.trans h2)
  obtain ⟨z,⟨zb,_⟩,hz⟩ := fall_witness hg hw bD (by linarith)
  obtain ⟨i,⟨iu,iv⟩,hi⟩ := rise_witness hh hs (ua.trans va) (hu.trans hv)
  obtain ⟨j,⟨jv,_⟩,hj⟩ := fall_witness hh hs (vb.trans zb) (hz.trans hv)
  exact (not_lt_of_ge (hp i j (u0.trans iu) (iv.trans jv) hi)) hj

end SharpGap
