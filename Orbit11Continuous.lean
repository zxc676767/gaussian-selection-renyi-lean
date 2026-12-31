import Orbit11Radius

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {k l m : ℕ} {α h u d : ℝ} {D V : ℝ → ℝ}

theorem orbit11_on (hk : 0 < k) (l m : ℕ)
    (hc : ContinuousOn D (Ioo 0 1)) (hd : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ D u)
    (hv : ContinuousOn V (Ioo 0 1)) (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ V u) :
    ContinuousOn (fun u => orbit11J k l m u (D u) (-(V u*D u))) (Ioo 0 1) := by
  simp only [orbit11F_integral]
  refine continuousOn_of_dominated
    (fun _ _ => (orbit11F_cont _ _ _ _ _ _).aestronglyMeasurable)
    (fun u hu => ae_of_all _ (orbit11F_dom hk l m u (hp u hu) (hd u hu)))
    (integrable_gaussianPDFReal 0 1) (ae_of_all _ (fun t => ?_))
  have hΦ : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
    fun t => (gaussianPhi_deriv t).continuousAt
  have h₁ : ContinuousOn (fun u => t - V u*D u) (Ioo 0 1) := continuousOn_const.sub (hv.mul hc)
  have h₂ : ContinuousOn (fun u => t - V u*D u + u*D u) (Ioo 0 1) :=
    h₁.add (continuousOn_id.mul hc)
  have h₃ : ContinuousOn (fun u => t - V u*D u + D u) (Ioo 0 1) := h₁.add hc
  exact ((((hΦ.comp_continuousOn h₁).pow k).mul ((hΦ.comp_continuousOn h₂).pow l)).mul
    ((hΦ.comp_continuousOn h₃).pow m)).mul continuousOn_const

theorem orbit11_scores_on (hk : 0 < k) (l m : ℕ)
    (hc : ContinuousOn D (Ioo 0 1)) (hd : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ D u) :
    ContinuousOn (fun u => orbit11A k l m u (D u)) (Ioo 0 1) ∧
    ContinuousOn (fun u => orbit11B k l m u (D u)) (Ioo 0 1) ∧
    ContinuousOn (fun u => orbit11C k l m u (D u)) (Ioo 0 1) := by
  refine ⟨?_,orbit11_on hk l m hc hd continuousOn_id (fun _ hi => hi.1.le),?_⟩
  · simpa only [orbit11A,zero_mul,neg_zero] using
      orbit11_on (V := fun _ => 0) hk l m hc hd continuousOn_const (fun _ _ => le_rfl)
  simpa only [orbit11C,one_mul] using
    orbit11_on (V := fun _ => 1) hk l m hc hd continuousOn_const (fun _ _ => zero_le_one)

theorem orbit11_power_on (hk : 0 < k) (l m : ℕ) (ha : 1 < α) (hd : 0 ≤ d) :
    ContinuousOn (fun u => orbit11Power k l m α u d) (Ioo 0 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := orbit11_scores_on (D := fun _ => d) hk l m continuousOn_const
    (fun _ _ => hd)
  have hc : Continuous (fun x : ℝ => x ^ α) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Real.hasDerivAt_rpow_const (x := t) (p := α) (Or.inr ha.le)).continuousAt
  exact ((continuousOn_const.mul (hc.comp_continuousOn h₁)).add
    (continuousOn_const.mul (hc.comp_continuousOn h₂))).add
    (continuousOn_const.mul (hc.comp_continuousOn h₃))

theorem Orbit11Shape.scale (H : Orbit11Shape k l m u) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    Orbit11Scale k l m α h u (orbit11Radius k l m α h u) := by
  obtain ⟨d,hd,_⟩ := H.scale_unique ha lo hi
  rwa [H.radius_eq ha hd]

theorem orbit11_radius_on (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ContinuousOn (orbit11Radius k l m α h) (Ioo 0 1) := by
  have H (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : Orbit11Shape k l m v := ⟨hk,hm,hv.1,hv.2⟩
  have S (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) := (H v hv).scale ha lo hi
  intro u hu
  apply tendsto_order.2
  constructor
  · intro a h₀
    by_cases had : 0 ≤ a
    · have h₁ := (H u hu).power_strict ha (mem_Ici.mpr had)
        (mem_Ici.mpr (S u hu).1.le) h₀
      rw [(S u hu).2] at h₁
      have hc := (orbit11_power_on hk l m ha had u hu).tendsto.eventually (Iio_mem_nhds h₁)
      filter_upwards [self_mem_nhdsWithin,hc] with v hv he
      refine ((H v hv).power_strict ha).lt_iff_lt (mem_Ici.mpr had)
        (mem_Ici.mpr (S v hv).1.le) |>.mp ?_
      rw [(S v hv).2]
      exact he
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (lt_of_not_ge had).trans (S v hv).1
  intro b h₀
  have hbd := ((S u hu).1.trans h₀).le
  have h₁ := (H u hu).power_strict ha (mem_Ici.mpr (S u hu).1.le)
    (mem_Ici.mpr hbd) h₀
  rw [(S u hu).2] at h₁
  have hc := (orbit11_power_on hk l m ha hbd u hu).tendsto.eventually (Ioi_mem_nhds h₁)
  filter_upwards [self_mem_nhdsWithin,hc] with v hv he
  refine ((H v hv).power_strict ha).lt_iff_lt (mem_Ici.mpr (S v hv).1.le)
    (mem_Ici.mpr hbd) |>.mp ?_
  rw [(S v hv).2]
  exact he

end Selection
