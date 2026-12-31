import Orbit11Trim

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

abbrev Orbit11Cube := ℝ × ℝ × ℝ

def orbit11Box (δ : ℝ) : Set Orbit11Cube :=
  Ioo δ (1-δ) ×ˢ Ioo δ (1-δ) ×ˢ Ioo δ (1-δ)

def orbit11ClosedBox (δ : ℝ) : Set Orbit11Cube :=
  Icc δ (1-δ) ×ˢ Icc δ (1-δ) ×ˢ Icc δ (1-δ)

def orbit11Volume (F : Orbit11Cube → ℝ) (δ t : ℝ) :=
  ∫ x, (orbit11Box δ ∩ F ⁻¹' Iio t).indicator (fun _ => (1:ℝ)) x

def orbit11BoxGap (F : Orbit11Cube → ℝ) (δ : ℝ) :=
  orbit11Length (fun t => ¬0 < orbit11Volume F δ t)

def orbit11BoxTest (F : Orbit11Cube → ℝ) :=
  orbit11Length (fun δ => ¬0 < orbit11BoxGap F δ)

variable {δ ε t : ℝ} {F : Orbit11Cube → ℝ}

theorem orbit11_box_open (δ : ℝ) : IsOpen (orbit11Box δ) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem orbit11_box_compact (δ : ℝ) : IsCompact (orbit11ClosedBox δ) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem orbit11_box_sub (δ : ℝ) : orbit11Box δ ⊆ orbit11ClosedBox δ := by
  rintro x ⟨⟨ha,hb⟩,⟨hc,hd⟩,he,hf⟩
  exact ⟨⟨ha.le,hb.le⟩,⟨hc.le,hd.le⟩,he.le,hf.le⟩

theorem orbit11_closed_sub (h : ε < δ) : orbit11ClosedBox δ ⊆ orbit11Box ε := by
  have h' := sub_lt_sub_left h 1
  rintro x ⟨⟨ha,hb⟩,⟨hc,hd⟩,he,hf⟩
  exact ⟨⟨h.trans_le ha,hb.trans_lt h'⟩,⟨h.trans_le hc,hd.trans_lt h'⟩,
    h.trans_le he,hf.trans_lt h'⟩

theorem orbit11_box_mono (h : ε ≤ δ) : orbit11Box δ ⊆ orbit11Box ε := by
  rcases h.eq_or_lt with rfl|h
  · exact Set.Subset.rfl
  exact (orbit11_box_sub δ).trans (orbit11_closed_sub h)

theorem orbit11_box_interior {x : Orbit11Cube} (hx : x ∈ orbit11Box 0) :
    ∃ δ ∈ Ioo (0:ℝ) 1, x ∈ orbit11Box δ := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,he,hf⟩ := hx
  have h : 0 < min (min x.1 (1-x.1))
      (min (min x.2.1 (1-x.2.1)) (min x.2.2 (1-x.2.2))) := by
    simp only [lt_min_iff]
    exact ⟨⟨ha,by linarith⟩,⟨hc,by linarith⟩,he,by linarith⟩
  obtain ⟨r,hr,hs⟩ := exists_between h
  simp only [lt_min_iff] at hs
  obtain ⟨⟨ha',hb'⟩,⟨hc',hd'⟩,he',hf'⟩ := hs
  exact ⟨r,⟨hr,by linarith⟩,⟨ha',by linarith⟩,⟨hc',by linarith⟩,he',by linarith⟩

theorem orbit11_volume (hc : ContinuousOn F (orbit11Box 0)) (hd : 0 < δ) :
    0 < orbit11Volume F δ t ↔ ∃ x ∈ orbit11Box δ, F x < t := by
  let S := orbit11Box δ ∩ F ⁻¹' Iio t
  have ho : IsOpen S := (hc.mono (orbit11_box_mono hd.le)).isOpen_inter_preimage
    (orbit11_box_open δ) isOpen_Iio
  have hf : volume S < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (show S ⊆ orbit11ClosedBox δ from
      fun _ h => orbit11_box_sub δ h.1)) ?_
    exact (orbit11_box_compact δ).measure_lt_top
  rw [orbit11Volume,integral_indicator_const _ ho.measurableSet,smul_eq_mul]
  change 0 < (volume S).toReal * 1 ↔ S.Nonempty
  rw [mul_one,ENNReal.toReal_pos_iff,and_iff_left hf,ho.measure_pos_iff volume]

theorem orbit11_box_gap (hc : ContinuousOn F (orbit11Box 0)) (hd : 0 < δ) :
    (¬0 < orbit11BoxGap F δ) ↔
      ∀ t ∈ Ioo (0:ℝ) 1, ∃ x ∈ orbit11Box δ, F x < t := by
  have h : 0 < orbit11BoxGap F δ ↔
      ∃ t ∈ Ioo (0:ℝ) 1, ¬0 < orbit11Volume F δ t := by
    apply orbit11_length_down
    intro x _ y _ hxy hno hx
    obtain ⟨u,hu,ht⟩ := (orbit11_volume hc hd).mp hx
    exact hno ((orbit11_volume hc hd).mpr ⟨u,hu,ht.trans_le hxy⟩)
  simp only [h,not_exists,not_and,not_not]
  simp only [orbit11_volume hc hd]

end Selection
