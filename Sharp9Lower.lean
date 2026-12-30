import Tri8Inside
import Sharp9Diagonal

/-! A reverse comparison yields strict negativity throughout an
explicit strip below the critical order, including both tie edges. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open SharpGap

theorem sharp9_reverse (hp : Law p) (hn : (positiveSupport p).card = 3)
    {A C : ℝ} (h : ∀ i, 0 < p i → C ≤ v i ∧ v i ≤ A) (B : ℝ) :
    let J := gaussianJ p v
    J B ≤ tri8Ref (B-C) ∧ deriv tri8Ref (B-A) ≤ deriv J B ∧
      deriv (deriv J) B ≤ deriv (deriv tri8Ref) (B-C) := by
  dsimp only
  have hk := nearKernel hp v
  have hg := nearKernel triadLaw_prob 0
  have hw := fun t => tri8_kernel hn h t B
  refine ⟨tri8_order_integral (f := gaussianOmega) (hk.2.2 B) (hg.2.2 (B-C))
    (fun t => (gaussianOmega_pos t).le) (fun t => (hw t).2),?_,?_⟩
  · obtain ⟨hi,ei⟩ := momentZone_first hg (B-A)
    obtain ⟨hj,ej⟩ := momentZone_first hk B
    change deriv (momentZoneJ (gaussianK triadLaw 0)) (B-A) ≤
      deriv (momentZoneJ (gaussianK p v)) B
    rw [ei.deriv,ej.deriv]
    exact tri8_order_integral (f := fun t => gaussianOmega t * millsL t) hi hj
      (fun t => (mul_pos (gaussianOmega_pos t) (millsL_pos t)).le) (fun t => (hw t).1)
  obtain ⟨hi,ei⟩ := momentZone_second hk B
  obtain ⟨hj,ej⟩ := momentZone_second hg (B-C)
  change deriv (deriv (momentZoneJ (gaussianK p v))) B ≤
    deriv (deriv (momentZoneJ (gaussianK triadLaw 0))) (B-C)
  rw [ei.deriv,ej.deriv]
  exact tri8_order_integral (f := fun t => gaussianOmega t * millsQ t) hi hj
    (fun t => (mul_pos (gaussianOmega_pos t) (millsQ_pos t)).le) (fun t => (hw t).2)

theorem sharp9_reverse_bounds {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (he' : e ≤ 0.12) :
    tri8Ref e ≤ 1/3+0.49*e ∧
    tri8A-0.414*d ≤ deriv tri8Ref (-d) ∧
    deriv (deriv tri8Ref) e ≤ tri8B+e/3 := by
  have h0 : tri8Ref 0 = 1/3 := triad_score_origin (fun _ => by norm_num [triadLaw])
  have h1 : deriv tri8Ref 0 = tri8A := triadJ_first.deriv
  have h2 : deriv (deriv tri8Ref) 0 = tri8B := triadJ_second.deriv
  have hj : Differentiable ℝ tri8Ref := gaussianJ_differentiable triadLaw_prob 0
  have hk : Differentiable ℝ (deriv tri8Ref) := gaussianJ_twice triadLaw_prob 0
  have hs : Differentiable ℝ (deriv (deriv tri8Ref)) := gaussianJ_thrice triadLaw_prob 0
  have hB : tri8B ≤ 0.414 := sharp9_enclosures.2.2.1.2
  have hi : StrictMono (deriv (deriv tri8Ref)) :=
    strictMono_of_deriv_pos (gaussianJ_third_pos triadLaw_prob 0)
  refine ⟨?_,?_,?_⟩
  · rcases he.eq_or_lt with h|h
    · rw [← h,h0]; norm_num
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope tri8Ref (deriv tri8Ref) h
      (fun z _ => (hj z).continuousAt.continuousWithinAt) (fun z _ => (hj z).hasDerivAt)
    have hb := (tri8_ref_bounds hd ht.1.le (by linarith only [ht.2,he'])).2.1
    have hl : deriv tri8Ref t ≤ 0.49 := by
      linarith only [hb,ht.2,he',tri8_constants.2.1]
    rw [sub_zero,h0] at ht'
    linarith only [(div_le_iff₀ h).mp (ht'.symm.trans_le hl)]
  · rcases hd.eq_or_lt with h|h
    · rw [← h,neg_zero,h1]; norm_num
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (deriv tri8Ref) (deriv (deriv tri8Ref))
      (neg_neg_of_pos h) (fun z _ => (hk z).continuousAt.continuousWithinAt)
      (fun z _ => (hk z).hasDerivAt)
    have hl := (hi ht.2).le.trans (h2.trans_le hB)
    rw [zero_sub,neg_neg,h1] at ht'
    linarith only [(div_le_iff₀ h).mp (ht'.symm.trans_le hl)]
  have hm : StrictAnti (fun t => deriv (deriv tri8Ref) t - t/3) := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [((hs t).hasDerivAt.sub ((hasDerivAt_id' t).div_const 3)).deriv]
    exact sub_neg.mpr (gaussianJ_third_lt_third triadLaw_prob 0 t)
  have hu : deriv (deriv tri8Ref) e - e/3 ≤ deriv (deriv tri8Ref) 0 - 0/3 :=
    hm.antitone he
  linarith only [hu,h2]

theorem sharp9_neg {d e J S Q : ℝ} (ha : 1 < α) (ht : α < triadOrder)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 2*(d+e) ≤ triadOrder-α)
    (hj : J ≤ tri8Ref e) (hs : deriv tri8Ref (-d) ≤ S)
    (hq : Q ≤ deriv (deriv tri8Ref) e) (hp : 0 < Q) :
    (α-1-1)*S^2 + J*Q < 0 := by
  have ht' := triad_interval.2
  have he' : e ≤ 0.12 := by linarith only [hg,ha,hd,ht']
  obtain ⟨hJ,hS,hQ⟩ := sharp9_reverse_bounds hd he he'
  have hu : tri8A ≤ 0.4232 := sharp9_enclosures.2.1.2
  have hv : tri8B ≤ 0.414 := sharp9_enclosures.2.2.1.2
  obtain ⟨_,_,hA,_,_,hAB⟩ := tri8_constants
  have hS' : tri8A^2-0.351*d ≤ S^2 := by
    linarith only [sq_nonneg (S-tri8A),
      mul_le_mul_of_nonneg_right (hS.trans hs) tri8_constants.1.le,
      mul_le_mul_of_nonneg_right hu hd,hd]
  have hJ' : J*Q ≤ (1/3)*tri8B + 0.335*e := by
    have hQ' : Q ≤ 0.454 := by linarith only [hq,hQ,hv,he']
    linarith only [mul_le_mul_of_nonneg_right (hj.trans hJ) hp.le,
      mul_le_mul_of_nonneg_left hQ' he,hq,hQ,he]
  have ha' : 0 < 2-α := by linarith only [ht,ht']
  linarith only [mul_le_mul_of_nonneg_left hS' ha'.le,hJ',hAB,
    mul_le_mul_of_nonneg_left hA (sub_pos.mpr ht).le,
    mul_le_mul_of_nonneg_right ha.le hd,hg,he,hd,ht]

theorem sharp9_divided_reverse {a b c : ℝ} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hab : b ≤ a) (hbc : c ≤ b) (hac : c < a)
    (hg : StrictAntiOn (deriv f) (Icc c a)) :
    divided f a b - divided f b c < 0 := by
  have hm (x y : ℝ) (h : x < y) : ∃ z ∈ Ioo x y, deriv f z = divided f y x := by
    rw [divided,if_neg h.ne]
    exact exists_hasDerivAt_eq_slope f (deriv f) h
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivAt)
  rw [sub_neg]
  rcases hab.eq_or_lt with e|e
  · subst b
    obtain ⟨t,ht,he⟩ := hm c a hac
    rw [← he,divided,if_pos rfl]
    exact hg (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hac.le) ht.2
  obtain ⟨t,ht,he⟩ := hm b a e
  have ht' : t ∈ Icc c a := ⟨hbc.trans ht.1.le,ht.2.le⟩
  rw [← he]
  rcases hbc.eq_or_lt with h|h
  · subst c
    rw [divided,if_pos rfl]
    exact hg (left_mem_Icc.mpr e.le) ht' ht.1
  obtain ⟨z,hz,hz'⟩ := hm c b h
  rw [← hz']
  exact hg ⟨hz.1.le,hz.2.le.trans hab⟩ ht' (hz.2.trans ht.1)

variable {a b c : ℝ} {i j l : Fin n}

theorem sharp9_reverse_curvature (hp : Law p) (ha : 1 < α)
    (hab : b ≤ a) (hbc : c ≤ b) (hac : c < a)
    (h : ∀ t ∈ Icc c a, (α-1-1)*(deriv (gaussianJ p v) t)^2 +
      gaussianJ p v t * deriv (deriv (gaussianJ p v)) t < 0) :
    divided (scorePower p v α) a b - divided (scorePower p v α) b c < 0 := by
  have hp' := gaussianJ_pos hp v
  have hd := gaussianJ_differentiable hp v
  have h2 (t : ℝ) := short_power_second hp' hd ((gaussianJ_twice hp v) t).hasDerivAt (α-1)
  unfold scorePower
  refine sharp9_divided_reverse (fun t =>
    ((hd t).hasDerivAt.rpow_const (Or.inl (hp' t).ne')).differentiableAt) hab hbc hac ?_
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ => (h2 t).continuousAt.continuousWithinAt)
  intro t ht
  rw [(h2 t).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ha) (rpow_pos_of_pos (hp' t) _)) (h t (interior_subset ht))

theorem sharp9_below (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hl : 0 < p l)
    (hij : i ≠ j) (hjl : j ≠ l) (h1 : v j ≤ v i) (h2 : v l ≤ v j) (h3 : v l < v i)
    (ha : 1 < α) (hg : 2*(v i-v l) ≤ triadOrder-α) :
    divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v l) < 0 := by
  have ht : α < triadOrder := by linarith only [hg,h3]
  have h := tri8_range hn hi hj hl hij hjl h1 h2 h3
  apply sharp9_reverse_curvature hp ha h1 h2 h3
  intro t hy
  obtain ⟨hJ,hS,hQ⟩ := sharp9_reverse hp hn h t
  rw [show t-v i = -(v i-t) by ring] at hS
  exact sharp9_neg ha ht (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)
    (by linarith only [hg]) hJ hS hQ (gaussianJ_second_pos hp v t)

def Sharp9Local (α : ℝ) : Prop :=
  ∃ r > (0:ℝ), ∀ {m : ℕ} {u w : Fin m → ℝ} {i j l : Fin m}, Law u →
    (positiveSupport u).card = 3 → 0 < u i → 0 < u j → 0 < u l →
    i ≠ j → i ≠ l → j ≠ l → w l ≤ w j → w j ≤ w i → w l < w i →
    w i-w l ≤ r →
    0 < divided (scorePower u w α) (w i) (w j) - divided (scorePower u w α) (w j) (w l)

theorem sharp9_local_iff (ha : 1 < α) : Sharp9Local α ↔ triadOrder ≤ α := by
  constructor
  · rintro ⟨r,hr,hs⟩
    by_contra! ht
    let d := min r ((triadOrder-α)/2)
    have hd : 0 < d := lt_min hr (half_pos (sub_pos.mpr ht))
    have hr' : d ≤ r := min_le_left _ _
    have hd' : d ≤ (triadOrder-α)/2 := min_le_right _ _
    let w := tri8Prices d 0
    have hw : w 0-w 1 = d ∧ w 1-w 2 = 0 := tri8_labels d 0
    have h1 : w 1 ≤ w 0 := by linarith only [hw.1,hd]
    have h2 : w 2 ≤ w 1 := by linarith only [hw.2]
    have h3 : w 2 < w 0 := by linarith only [hw.1,hw.2,hd]
    have h4 := hs (w := w) triadLaw_prob tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
      (by decide) (by decide) (by decide) h2 h1 h3 (by linarith only [hw.1,hw.2,hr'])
    have h5 := sharp9_below (v := w) triadLaw_prob tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
      (by decide) (by decide) h1 h2 h3 ha (by linarith only [hw.1,hw.2,hd'])
    exact (not_lt_of_ge h4.le) h5
  intro ht
  obtain ⟨r,hr,hs⟩ := sharp9_diagonal
  refine ⟨r,hr.1,?_⟩
  intro m u w i j l
  exact hs (u := u) (w := w) (i := i) (j := j) (l := l) ht

theorem sharp9_necessary (ha : 1 < α) (hr : RankThree α) : triadOrder ≤ α := by
  apply (sharp9_local_iff ha).mp
  refine ⟨4,by norm_num,?_⟩
  intro m u w i j l hp hn hi hj hl hij hil hjl h2 h1 h3 hs
  exact hr hp hn hi hj hl hij hil hjl h2 h1 h3 (by linarith only [hs])

theorem sharp9_tilt_unique :
    (∃ r > (0:ℝ), Sharp9Test κ (triadOrder-1) r) ↔ κ = sharp9Kappa := by
  constructor
  · rintro ⟨r,hr,hc⟩
    have h0 : tiltMargin sharp9P (triadOrder-1) κ 0 = 0 := by
      simp only [tiltMargin,sharp9_P0,sharp9_P2,sharp9_P1]
      linarith only [sharp9_D0]
    have hm : IsLocalMin (tiltMargin sharp9P (triadOrder-1) κ) 0 := by
      show ∀ᶠ t in 𝓝 (0:ℝ),
        tiltMargin sharp9P (triadOrder-1) κ 0 ≤ tiltMargin sharp9P (triadOrder-1) κ t
      filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hr)
        (by linarith only [hr] : 0 < 2*r/3)] with t ht
      exact h0.trans_le (hc.2.2 t ht)
    have hp := nearUniform_law (by decide : 0 < 3)
    have hd : Differentiable ℝ sharp9P := gaussianJ_differentiable hp 0
    have hd2 : Differentiable ℝ (deriv sharp9P) := gaussianJ_twice hp 0
    have hd3 : Differentiable ℝ (deriv (deriv sharp9P)) := gaussianJ_thrice hp 0
    have h := hm.hasDerivAt_eq_zero (sharp9_margin_deriv hd hd2 hd3 (triadOrder-1) κ 0)
    rw [sharp9Prime,sharp9_P0,sharp9_P3,sharp9_P2,sharp9_P1] at h
    have hb : 3/(4*√π) ≠ 0 := by positivity
    apply mul_right_cancel₀ hb
    unfold sharp9Kappa sharp9Tune
    rw [sub_mul,div_mul_cancel₀ _ hb]
    linarith only [h]
  rintro rfl
  obtain ⟨r,hr,hc⟩ := sharp9_critical.2.2
  exact ⟨r,hr.1,hc⟩

end Selection
