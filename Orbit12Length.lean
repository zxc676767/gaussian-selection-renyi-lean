import Orbit12Mix

/-! Exact length tests, including contacts occupying zero length in
the original domain. These facts apply to arbitrary continuous curves. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

variable {a b t : ℝ} {s : Set ℝ} {f : ℝ → ℝ}

def orbit12Length (s : Set ℝ) := ∫ x, s.indicator (fun _ => (1:ℝ)) x

theorem orbit12_length (hs : MeasurableSet s) :
    orbit12Length s = (volume s).toReal := by
  rw [orbit12Length,integral_indicator_const _ hs,smul_eq_mul]
  change (volume s).toReal * 1 = _
  rw [mul_one]

theorem orbit12_length_pos (hs : MeasurableSet s) (hb : s ⊆ Ioo a b) :
    0 < orbit12Length s ↔ 0 < volume s := by
  rw [orbit12_length hs,ENNReal.toReal_pos_iff]
  exact and_iff_left (lt_of_le_of_lt (measure_mono hb) (by
    rw [Real.volume_Ioo];exact ENNReal.ofReal_lt_top))

theorem orbit12_positive_span (hs : s.OrdConnected) (hb : s ⊆ Ioo a b) :
    0 < orbit12Length s ↔ ∃ u ∈ s, ∃ v ∈ s, u < v := by
  rw [orbit12_length_pos hs.measurableSet hb]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := nonempty_of_measure_ne_zero h.ne'
    by_contra! he
    have hsub : s ⊆ {u} := fun v hv => mem_singleton_iff.mpr
      (le_antisymm (he u hu v hv) (he v hv u hu))
    have h0 := measure_mono (μ := (volume : Measure ℝ)) hsub
    rw [measure_singleton] at h0
    exact h.not_le h0
  rintro ⟨u,hu,v,hv,h⟩
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr h)).trans_le
    (measure_mono (Ioo_subset_Icc_self.trans (hs.out' hu hv)))

theorem orbit12_strict_span (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    0 < orbit12Length {x ∈ Ioo a b | t < f x} ↔ ∃ x ∈ Icc a b, t < f x := by
  have hop : IsOpen {x ∈ Ioo a b | t < f x} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,ht⟩
    have hc := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact inter_mem (isOpen_Ioo.mem_nhds hx) (hc.eventually (lt_mem_nhds ht))
  rw [orbit12_length_pos hop.measurableSet (show {x ∈ Ioo a b | t < f x} ⊆ Ioo a b
      from fun _ h => h.1),hop.measure_pos_iff volume]
  constructor
  · rintro ⟨x,hx,ht⟩
    exact ⟨x,Ioo_subset_Icc_self hx,ht⟩
  rintro ⟨x,hx,ht⟩
  by_contra hn
  have hle : ∀ y ∈ Ioo a b, f y ≤ t := fun y hy =>
    le_of_not_gt fun h => hn ⟨y,hy,h⟩
  have hc : ContinuousOn f (closure (Ioo a b)) := by rwa [closure_Ioo hab.ne]
  have hx' : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  exact ht.not_le (le_on_closure (g := fun _ => t) hle hc continuousOn_const hx')

def orbit12Peak (f : ℝ → ℝ) (a b : ℝ) :=
  -2 + orbit12Length {t ∈ Ioo (-2:ℝ) 2 | 0 < orbit12Length {x ∈ Ioo a b | t < f x}}

theorem orbit12_peak (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hb : ∀ x ∈ Icc a b, f x ∈ Icc (-2) 2) :
    ∃ x ∈ Icc a b, orbit12Peak f a b = f x ∧ ∀ y ∈ Icc a b, f y ≤ f x := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf
  have he := isMaxOn_iff.mp hm
  refine ⟨x,hx,?_,he⟩
  have hS : {t ∈ Ioo (-2:ℝ) 2 | 0 < orbit12Length {y ∈ Ioo a b | t < f y}} =
      Ioo (-2) (f x) := by
    ext t
    constructor
    · rintro ⟨ht,h⟩
      obtain ⟨y,hy,hy'⟩ := (orbit12_strict_span hab hf).mp h
      exact ⟨ht.1,hy'.trans_le (he y hy)⟩
    intro ht
    exact ⟨⟨ht.1,ht.2.trans_le (hb x hx).2⟩,(orbit12_strict_span hab hf).mpr ⟨x,hx,ht.2⟩⟩
  rw [orbit12Peak,hS,orbit12_length measurableSet_Ioo,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hb x hx).1)]
  ring

end Selection
