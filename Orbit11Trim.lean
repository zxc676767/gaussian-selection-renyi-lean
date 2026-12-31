import Orbit11Length

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory
variable {F : ℝ → ℝ} {a b t : ℝ}

theorem orbit11_length_down {P : ℝ → Prop}
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x ≤ y → P y → P x) :
    0 < orbit11Length P ↔ ∃ x ∈ Ioo (0:ℝ) 1, P x := by
  let S := {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ P x}
  have ho : S.OrdConnected := by
    refine ⟨?_⟩
    intro x hx y hy z hz
    have h : z ∈ Ioo (0:ℝ) 1 :=
      ⟨hx.1.1.trans_le hz.1,hz.2.trans_lt hy.1.2⟩
    exact ⟨h,hd z h y hy.1 hz.2 hy.2⟩
  have hf : volume S < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (show S ⊆ Ioo (0:ℝ) 1 from fun _ h => h.1)) ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  rw [orbit11Length,integral_indicator_const _ ho.measurableSet,smul_eq_mul]
  change 0 < (volume S).toReal * 1 ↔ S.Nonempty
  rw [mul_one,ENNReal.toReal_pos_iff,and_iff_left hf]
  constructor
  · intro h
    by_contra hn
    have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [he,measure_empty] at h
    exact lt_irrefl _ h
  rintro ⟨y,hy⟩
  have hs : Ioo 0 y ⊆ S := by
    intro x hx
    have h : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hy.1.2⟩
    exact ⟨h,hd x h y hy.1 hx.2.le hy.2⟩
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hy.1.1)).trans_le (measure_mono hs)

def orbit11Near (F : ℝ → ℝ) (a b t : ℝ) :=
  orbit11Length (fun u => u ∈ Ioo a b ∧ |F u| < t)

def orbit11Gap (F : ℝ → ℝ) (a b : ℝ) :=
  orbit11Length (fun t => ¬0 < orbit11Near F a b t)

def orbit11Trim (F : ℝ → ℝ) (a b : ℝ) :=
  orbit11Length (fun δ => ¬0 < orbit11Gap F (a+δ) (b-δ))

theorem orbit11_near (hc : ContinuousOn F (Ioo 0 1)) :
    0 < orbit11Near F a b t ↔
      ∃ u ∈ Ioo (0:ℝ) 1, u ∈ Ioo a b ∧ |F u| < t := by
  apply orbit11_length_open
  have he : {u | u ∈ Ioo (0:ℝ) 1 ∧ u ∈ Ioo a b ∧ |F u| < t} =
      Ioo a b ∩ (Ioo 0 1 ∩ (fun u => |F u|) ⁻¹' Iio t) := by
    ext u
    simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Iio]
    exact and_left_comm
  rw [he]
  exact isOpen_Ioo.inter (hc.abs.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)

theorem orbit11_gap (hc : ContinuousOn F (Ioo 0 1)) :
    (¬0 < orbit11Gap F a b) ↔
      ∀ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1, u ∈ Ioo a b ∧ |F u| < t := by
  have h : 0 < orbit11Gap F a b ↔
      ∃ t ∈ Ioo (0:ℝ) 1, ¬0 < orbit11Near F a b t := by
    apply orbit11_length_down
    intro x _ y _ hxy hno hx
    obtain ⟨u,hu,hw,ht⟩ := (orbit11_near hc).mp hx
    exact hno ((orbit11_near hc).mpr ⟨u,hu,hw,ht.trans_le hxy⟩)
  simp only [h,not_exists,not_and,not_not]
  simp only [orbit11_near hc]

theorem orbit11_trim (hc : ContinuousOn F (Ioo 0 1)) :
    0 < orbit11Trim F a b ↔
      ∃ δ ∈ Ioo (0:ℝ) 1, ¬0 < orbit11Gap F (a+δ) (b-δ) := by
  apply orbit11_length_down
  intro x _ y _ hxy hy
  refine (orbit11_gap hc).mpr (fun t ht => ?_)
  obtain ⟨u,hu,⟨h₁,h₂⟩,he⟩ := (orbit11_gap hc).mp hy t ht
  exact ⟨u,hu,⟨by linarith,by linarith⟩,he⟩

end Selection
