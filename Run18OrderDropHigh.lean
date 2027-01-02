import Run18OrderHitTest
import Bound11Closed

/-! Above the explicit threshold, the minimizing support cannot decrease when entropy increases across a direct change. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderdrop18B : ℝ := 1 - 4 / (3 * √3)

theorem orderdrop18_base : 0 < orderdrop18B ∧ 1 + orderdrop18B = triadOrder := by
  have h : 1 + orderdrop18B = triadOrder := by unfold orderdrop18B triadOrder; ring
  exact ⟨by linarith only [h,triad_interval.1],h⟩

theorem orderdrop18_index (hb : orderdrop18B ≤ b) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Supports false n (1+b) h = {i}) : ⌈exp h⌉₊ = i := by
  have ha := lt_add_of_pos_right 1 (orderdrop18_base.1.trans_le hb)
  have ht : triadOrder ≤ 1 + b := by rw [← orderdrop18_base.2]; gcongr
  obtain ⟨p,hp,he,_,hc,_,hm,_⟩ := gaussian_bound11_P ht hh
  have hm' : ⌈exp h⌉₊ ∈ Orbit11Supports false n (1+b) h :=
    (orbit11_supports_iff ha).mpr ⟨p,⟨hp,he,hm⟩,hc⟩
  simpa only [hs,mem_singleton_iff] using hm'

theorem orderdrop18_high (hb : orderdrop18B ≤ b) (hh : h ∈ Ioo 0 (log n)) :
    twinjump18J false n (1+b) h ≤ twinjump18J true n (1+b) h := by
  have ha := lt_add_of_pos_right 1 (orderdrop18_base.1.trans_le hb)
  obtain ⟨δ,hd,hl,hr,hs,ht⟩ := ordersides18_window ha hh
  obtain ⟨x,hx,hx'⟩ := exists_between (sub_lt_self h hd)
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_add_of_pos_right h hd)
  have hu : x ∈ Icc 0 (log n) := ⟨(sub_nonneg.mpr hl).trans hx.le,(hx'.trans hh.2).le⟩
  have hv : y ∈ Icc 0 (log n) := ⟨(hh.1.trans hy).le,hy'.le.trans hr⟩
  rw [← orderdrop18_index hb hu (hs x ⟨hx,hx'⟩),
      ← orderdrop18_index hb hv (ht y ⟨hy,hy'⟩)]
  exact Nat.ceil_mono (Real.exp_le_exp.mpr (hx'.trans hy).le)

end Selection
