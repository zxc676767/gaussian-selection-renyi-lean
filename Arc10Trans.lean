import Arc10Int
import Arc10Mix

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem arc10_translate {d x e u v : ℝ} (hd : 0 ≤ d) (hx : x ∈ Icc d e)
    (huv : u < v) {f : ℝ → ℝ} (hf : Pg9 f)
    (hs : ∀ t ∈ Ioo u v, f t < 0) {a : ℝ}
    (ht : ∀ t ∈ Ioi a, t ∉ Ioo u v → 0 ≤ f t)
    (hl : arc10I d (Ioi a) f < 0) (hr : arc10I e (Ioi a) f < 0) :
    arc10I x (Ioi a) f < 0 := by
  rcases hx.1.eq_or_lt with h1|h1
  · rwa [← h1]
  rcases hx.2.eq_or_lt with h2|h2
  · rwa [h2]
  obtain ⟨b,hb,c,hc,hu,hv⟩ := arc10_mix h1 h2 huv
  have he := arc10_sign (arc10_d d x e b c) (arc10_limit d x e b c)
    (arc10_bend d x e hb hc) huv hu hv
  apply lt_of_le_of_lt _ (add_neg (mul_neg_of_pos_of_neg hb hl) (mul_neg_of_pos_of_neg hc hr))
  have hi := arc10_integrable hd (S := Ioi a) measurableSet_Ioi hf
  have hj := arc10_integrable (hd.trans (hx.1.trans hx.2)) (S := Ioi a) measurableSet_Ioi hf
  unfold arc10I
  rw [← integral_mul_left,← integral_mul_left,← integral_add (hi.const_mul b) (hj.const_mul c)]
  apply integral_mono (arc10_integrable (hd.trans hx.1) measurableSet_Ioi hf)
    ((hi.const_mul _).add'' (hj.const_mul _))
  intro t
  by_cases ha : t ∈ Ioi a
  · simp only [indicator_of_mem ha]
    have hw : 0 ≤ arc10F d x e b c t * f t := by
      by_cases hh : t ∈ Ioo u v
      · exact mul_nonneg_of_nonpos_of_nonpos ((he t).1 hh) (hs t hh).le
      exact mul_nonneg ((he t).2 hh) (ht t ha hh)
    have hm := mul_nonneg (gaussianOmega_pos t).le hw
    unfold arc10F at hm
    unfold arc10W
    linarith only [hm]
  simp [ha]

end Selection
