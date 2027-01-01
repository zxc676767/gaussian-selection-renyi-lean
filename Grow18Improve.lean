import Grow18Balance
import Grow18Entropy
import Grow18Cost

/-! Improvement at every nontrivial law with an inactive coordinate,
including at uniform laws on proper faces. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {i j k : Fin n}

theorem grow18_identity {D M d : ℝ} (hM : 1 ≤ M) :
    d*(D + d/(2*M)) - M*(d/(2*M))^2 = D*d + d^2/(4*M) := by
  have hm : 0 < M := by linarith only [hM]
  field_simp
  ring

theorem Grow18Face.improve (H : Grow18Face p i j k) (hij : p j ≤ p i) :
    ∃ q : Fin n → ℝ, Law q ∧ gaussianWidth q < gaussianWidth p ∧ seed18Sum q < seed18Sum p := by
  obtain ⟨r,hr⟩ := active_exists H.law
  obtain ⟨hi,hz,ht⟩ := canonical_scores n
  obtain ⟨c,hc⟩ := face_minimum hi hz H.law hr
  have hm := minimizing_mass hi (fun a => measurable_pi_apply a) ht hr c hc
  have hw : gaussianWidth p = gaussianFaceCost r p c := maxFaceOpt.attain H.law hr hc
  have he := calibrated_gaussianJ hm
  have hD : 0 ≤ c i - c j := by
    apply sub_nonneg.mpr
    apply (gaussianJ_strictMono H.law c).le_iff_le.mp
    rw [←he i H.pi',←he j H.pj]
    exact hij
  have heq (h : c i - c j = 0) : p i = p j :=
    (he i H.pi').trans ((congrArg (gaussianJ p c) (sub_eq_zero.mp h)).trans (he j H.pj).symm)
  obtain ⟨C,hC,hlog⟩ := grow18_entropy H.pi' H.pj hD heq
  obtain ⟨M,hM,hb⟩ := grow18_quadratic H.law H.pi' hr hm
  let v := 16*M*C
  have hv : 0 < v := by
    have hM' : 0 < M := by linarith only [hM]
    have hC' : 0 < C := by linarith only [hC]
    unfold v
    positivity
  let A := ∫ x, grow18Error j k v x ∂gaussianSpace n
  obtain ⟨u,d,hd,hs,hy,hB,h₁,h₂⟩ := grow18_balance hC hM hD H.pj hb A
  have hq := H.move hd (exp_pos _) hy
  refine ⟨_,hq,?_,?_⟩
  · have hT : v*(u/v) = u := mul_div_cancel₀ u hv.ne'
    have h := H.width hr hq hw hB hv hT
    rw [grow18_identity hM] at h
    exact sub_neg.mp (h.trans_lt (sub_neg.mpr h₂))
  apply sub_neg.mp
  rw [H.entropy,log_exp]
  linarith only [h₁,hlog d _ hd.le ⟨(exp_pos _).le,hs⟩ hy]

theorem grow18_improve (hp : Law p) (hw : 0 < gaussianWidth p)
    (hs : (positiveSupport p).card < n) :
    ∃ q : Fin n → ℝ, Law q ∧ gaussianWidth q < gaussianWidth p ∧ seed18Sum q < seed18Sum p := by
  have hn := support_pos hp
  have htwo : 1 < (positiveSupport p).card := by
    exact lt_of_le_of_ne hn (fun h => hw.ne' (orbit12_vertex hp h.symm))
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (positiveSupport p) p (Finset.card_pos.mp hn)
  obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp htwo
  have hj : ∃ j ∈ positiveSupport p, i ≠ j := by
    by_cases h : i = a
    · exact ⟨b,hb,h.symm ▸ hne⟩
    exact ⟨a,ha,h⟩
  obtain ⟨j,hj,hij⟩ := hj
  have hk : ∃ k, p k = 0 := by
    by_contra! h
    have hu : positiveSupport p = Finset.univ := by
      ext l
      simp [mem_positiveSupport,(hp.1 l).lt_of_ne (h l).symm]
    simp [hu] at hs
  obtain ⟨k,hk⟩ := hk
  exact Grow18Face.improve ⟨hp,hij,mem_positiveSupport.mp hi,
    mem_positiveSupport.mp hj,hk⟩ (hm j hj)

end Selection
