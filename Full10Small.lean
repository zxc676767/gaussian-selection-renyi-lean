import Full10Force
import Full10Log
import Full10Levels
import Short9Axis

/-! A direct low-order proof, independent of the cutoff integral tests.
The same argument handles large entropy by an initial score bound. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.full10_36 (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb : α-1 ≤ 1/36) : Full10Window α p v := by
  intro t ht hu he hlog
  have hm := (hs.full10_force hb ht.le he.le).le
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hy : 1.25 ≤ gaussianM p v t-t := by
    by_contra! h
    exact (full10_long hs.law (fun i hi => (hv i hi).1) hs.top (sub_pos.mpr ha) hb
      hm hu (by linarith only [h])).not_le hlog
  linarith only [short9_dual_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le hm hu hy]

theorem PriceSolution.full10_axis (hs : PriceSolution α h p v)
    (hr : 11/3 ≤ gaussianM p v 0) : Full10Window α p v := by
  intro t ht hm _ _
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨h1,h2⟩ := hs.short9_axis_barrier hr ht hm
  rcases le_total (gaussianM p v t) 3.75 with hu|hu
  · have h3 := hr.trans (gaussianM_increasing hs.law v ht).le
    have hd := short9_inner_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le
      (by linarith only [h3]) hu (h2 hu)
    linarith only [hd]
  have hd := short9_dual_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le hu hm h1
  linarith only [hd]

theorem full10_levels_36 [NeZero n] (ha : 1 < α) (hb : α ≤ 37/36)
    (hp : Law p) (he : entropy α p = h) : Full10Levels α h p :=
  full10_levels ha hp he (fun _ hs => hs.full10_36 ha (by linarith only [hb]))

theorem full10_levels_large [NeZero n] (ha : 1 < α) (hh : α*10.3 ≤ (α-1)*h)
    (hp : Law p) (he : entropy α p = h) : Full10Levels α h p :=
  full10_levels ha hp he (fun _ hs => hs.full10_axis (hs.gap8_entropy_score ha
    ((mul_le_mul_of_nonneg_left short9_axis_threshold (zero_lt_one.trans ha).le).trans hh)))

end Selection
