import Cap10Base
import TriadMomentsBase

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem arc10_slope {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, g t * (b-a) = f b-f a := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn (fun t _ => h t)
  exact ⟨t,ht,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

theorem arc10_left {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hl : Tendsto f atBot (𝓝 0)) {a : ℝ} (ha : f a ≤ 0) :
    ∃ t < a, g t ≤ 0 := by
  by_contra! hn
  have hi {u v : ℝ} (hu : u < v) (hv : v ≤ a) : f u < f v := by
    obtain ⟨t,ht,he⟩ := arc10_slope h hu
    exact sub_pos.mp (lt_of_lt_of_eq (mul_pos (hn t (ht.2.trans_le hv)) (sub_pos.mpr hu)) he)
  let b := a-1
  have hb : b < a := sub_lt_self _ one_pos
  obtain ⟨u,hu,hu'⟩ := ((hl.eventually (lt_mem_nhds ((hi hb le_rfl).trans_le ha))).and
    (eventually_lt_atBot b)).exists
  exact (hi hu' hb.le).asymm hu

def Arc10Bend (g : ℝ → ℝ) : Prop :=
  ∀ a b c, a < b → b < c → g a ≤ 0 → g c ≤ 0 → 0 ≤ g b → g b = 0 ∧ g c = 0

theorem arc10_sign {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hl : Tendsto f atBot (𝓝 0)) (hg : Arc10Bend g) {u v : ℝ} (huv : u < v)
    (hu : f u = 0) (hv : f v = 0) (t : ℝ) :
    (t ∈ Ioo u v → f t ≤ 0) ∧ (t ∉ Ioo u v → 0 ≤ f t) := by
  obtain ⟨r,hr,he⟩ := arc10_slope h huv
  rw [hu,hv,sub_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_right (sub_pos.mpr huv).ne'
  obtain ⟨l,hl',hn⟩ := arc10_left h hl hu.le
  constructor
  · intro ht
    by_contra! hp
    obtain ⟨s,hs,hs'⟩ := arc10_slope h ht.1
    obtain ⟨w,hw,hw'⟩ := arc10_slope h ht.2
    have h1 : 0 < g s := pos_of_mul_pos_left (hs'.symm.trans_gt (sub_pos.mpr (hu.trans_lt hp)))
      (sub_nonneg.mpr ht.1.le)
    have h2 : g w < 0 := neg_of_mul_neg_left (hw'.trans_lt (sub_neg.mpr (hv.trans_lt hp)))
      (sub_nonneg.mpr ht.2.le)
    exact h1.ne (hg l s w (hl'.trans hs.1) (hs.2.trans hw.1) hn h2.le h1.le).1.symm
  intro ht
  by_contra! hp
  rcases lt_or_ge t u with ht'|ht'
  · obtain ⟨b,hb,hb'⟩ := arc10_left h hl hp.le
    obtain ⟨s,hs,hs'⟩ := arc10_slope h ht'
    have h1 : 0 < g s := pos_of_mul_pos_left (hs'.symm.trans_gt (sub_pos.mpr (hp.trans_eq hu.symm)))
      (sub_nonneg.mpr ht'.le)
    exact h1.ne (hg b s r (hb.trans hs.1) (hs.2.trans hr.1) hb' hz.le h1.le).1.symm
  have ht1 : u < t := lt_of_le_of_ne ht' (fun e => hp.ne ((congrArg f e.symm).trans hu))
  have ht2 : v < t := lt_of_le_of_ne (le_of_not_gt fun h => ht ⟨ht1,h⟩)
    (fun e => hp.ne ((congrArg f e.symm).trans hv))
  obtain ⟨s,hs,hs'⟩ := arc10_slope h ht2
  have h1 : g s < 0 := neg_of_mul_neg_left (hs'.trans_lt (sub_neg.mpr (hp.trans_eq hv.symm)))
    (sub_nonneg.mpr ht2.le)
  exact h1.ne (hg l r s (hl'.trans hr.1) (hr.2.trans hs.1) hn h1.le hz.ge).2

end Selection
