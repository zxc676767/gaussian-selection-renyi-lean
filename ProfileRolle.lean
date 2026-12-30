import ProfileClip
import ChordStationary

/-! The two pricing identities give roots on opposite sides of zero.
The rate condition forces a single strict minimum between those roots. -/
noncomputable section
open Real Set
namespace Selection

theorem profile_equal_point {a f : ℝ → ℝ} {l u β Λ S : ℝ}
    (hlu : l < u) (hβ : 0 < β) (hS : 0 < S)
    (ha : ∀ t ∈ Icc l u, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (he : β*(a u-a l) = Λ*(exp (-(β*l))-exp (-(β*u)))) :
    ∃ v ∈ Ioo l u, f v = Λ*S := by
  let G := Profiles.chordMeanPrimitive a β S Λ
  have hd (t : ℝ) (ht : t ∈ Icc l u) : HasDerivAt G
      (β * ((f t - Λ*S) * exp (-(β*t)))) t :=
    Profiles.chordMean_derivative hS (ha t ht)
  have hc : ContinuousOn G (Icc l u) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have heq : G l = G u := by
    unfold G Profiles.chordMeanPrimitive
    have hh := congrArg (fun z : ℝ => z*S) he
    dsimp only at hh
    linarith only [hh]
  obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_zero hlu hc heq
  rw [(hd v (Ioo_subset_Icc_self hv)).deriv] at hv'
  exact ⟨v,hv, sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hv').resolve_left hβ.ne')).resolve_right (exp_pos _).ne')⟩

theorem profile_turn {f g : ℝ → ℝ} {p q B L r z : ℝ}
    (hB : 0 < B) (hr : r ∈ Ioo (-p) 0) (hz : z ∈ Ioo 0 q) (hfr : f r = L) (hfz : f z = L)
    (hpos : ∀ t ∈ Icc (-p) q, 0 < f t) (hf : ∀ t ∈ Icc (-p) q, HasDerivAt f (f t * g t) t)
    (hg : ContinuousOn g (Icc (-p) q)) (hd : ∀ t ∈ Icc (-p) q, g t < B → 0 < deriv g t) :
    f 0 < L ∧ L < f (-p) ∧ g (-p) < 0 ∧ 0 < g z ∧
      (∀ t ∈ Icc 0 z, f t ≤ L) ∧ (∀ t ∈ Icc z q, L ≤ f t) := by
  have hc : ContinuousOn f (Icc (-p) q) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have hsub : Icc r z ⊆ Icc (-p) q := Icc_subset_Icc hr.1.le hz.2.le
  obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_zero (hr.2.trans hz.1) (hc.mono hsub) (hfr.trans hfz.symm)
  have hv0 : -p < v := hr.1.trans hv.1
  have hv1 : v < q := hv.2.trans hz.2
  have hvI := hsub (Ioo_subset_Icc_self hv)
  rw [(hf v hvI).deriv] at hv'
  have hvz : g v = 0 := (mul_eq_zero.mp hv').resolve_left (hpos v hvI).ne'
  have hgn (u : ℝ) (hu : -p ≤ u) (huv : u < v) : g u < 0 := by
    by_contra! hu'
    have hh := profile_cross_level hg hd ⟨hu,huv.le.trans hv1.le⟩ hvI huv hB hu'
    exact hh.ne' hvz
  have hgp (u : ℝ) (hu : u ≤ q) (hvu : v < u) : 0 < g u :=
    profile_cross_level hg hd hvI ⟨hv0.le.trans hvu.le,hu⟩ hvu hB hvz.ge
  have hfall : StrictAntiOn f (Icc (-p) v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right hv1.le))
    rw [interior_Icc]
    intro t ht
    have hti : t ∈ Icc (-p) q := ⟨ht.1.le,ht.2.le.trans hv1.le⟩
    rw [(hf t hti).deriv]
    exact mul_neg_of_pos_of_neg (hpos t hti) (hgn t ht.1.le ht.2)
  have hrise : StrictMonoOn f (Icc v q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hv0.le))
    rw [interior_Icc]
    intro t ht
    have hti : t ∈ Icc (-p) q := ⟨hv0.le.trans ht.1.le,ht.2.le⟩
    rw [(hf t hti).deriv]
    exact mul_pos (hpos t hti) (hgp t ht.2.le ht.1)
  have hl (t : ℝ) (ht : r < t) (ht' : t < z) : f t < L := by
    rcases le_total t v with h|h
    · exact (hfall ⟨hr.1.le,hv.1.le⟩ ⟨hr.1.le.trans ht.le,h⟩ ht).trans_eq hfr
    exact (hrise ⟨h,ht'.le.trans hz.2.le⟩ ⟨hv.2.le,hz.2.le⟩ ht').trans_eq hfz
  refine ⟨hl 0 hr.2 hz.1, hfr.symm.trans_lt
    (hfall (left_mem_Icc.mpr hv0.le) ⟨hr.1.le,hv.1.le⟩ hr.1),
    hgn _ le_rfl hv0, hgp _ hz.2.le hv.2, ?_, ?_⟩
  · intro t ht
    rcases ht.2.eq_or_lt with h|h
    · exact (by rw [h,hfz])
    exact (hl _ (hr.2.trans_le ht.1) h).le
  intro t ht
  exact hfz.symm.trans_le (hrise.monotoneOn ⟨hv.2.le,hz.2.le⟩ ⟨hv.2.le.trans ht.1,ht.2⟩ ht.1)

end Selection
