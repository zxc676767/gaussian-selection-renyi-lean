import Orbit11Order
import Orbit11Convex

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {k l m : ℕ} {α u h d : ℝ}

def orbit11Power (k l m : ℕ) (α u d : ℝ) : ℝ :=
  k * (orbit11A k l m u d)^α + l * (orbit11B k l m u d)^α + m * (orbit11C k l m u d)^α

def Orbit11Scale (k l m : ℕ) (α h u d : ℝ) : Prop :=
  0 < d ∧ orbit11Power k l m α u d = exp ((1-α)*h)

namespace Orbit11Shape
variable (H : Orbit11Shape k l m u)
include H

theorem power_cont (ha : 1 < α) :
    ContinuousOn (orbit11Power k l m α u) (Ici 0) := by
  have hc : Continuous (fun x : ℝ => x ^ α) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Real.hasDerivAt_rpow_const (x := t) (p := α) (Or.inr ha.le)).continuousAt
  exact ((continuousOn_const.mul (hc.comp_continuousOn H.cont_first)).add
    (continuousOn_const.mul (hc.comp_continuousOn H.cont_second))).add
    (continuousOn_const.mul (hc.comp_continuousOn H.cont_last))

theorem power_strict (ha : 1 < α) : StrictMonoOn (orbit11Power k l m α u) (Ici 0) := by
  intro d hd e he hde
  obtain ⟨hy,hx⟩ := H.sorted hd
  exact orbit11_exchange ha (Nat.cast_pos.mpr H.left) (Nat.cast_nonneg l)
    (Nat.cast_pos.mpr H.right) (H.score_pos d _).le (H.score_pos e _).le (H.score_pos e _).le
    hx hy (H.first_strict hde) (H.last_strict hd he hde) (H.total d) (H.total e)

theorem power_limit (ha : 1 < α) :
    Tendsto (orbit11Power k l m α u) atTop (𝓝 (Real.exp ((1-α)*Real.log k))) := by
  have hc : Continuous (fun x : ℝ => x ^ α) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Real.hasDerivAt_rpow_const (x := t) (p := α) (Or.inr ha.le)).continuousAt
  have h₁ := ((hc.tendsto _).comp H.limit_first).const_mul (k:ℝ)
  have h₂ := ((hc.tendsto _).comp H.limit_second).const_mul (l:ℝ)
  have h₃ := ((hc.tendsto _).comp H.limit_last).const_mul (m:ℝ)
  simpa only [orbit11Power,Function.comp_def,Real.zero_rpow (zero_lt_one.trans ha).ne',
    mul_zero,add_zero,equiprobablePower (Nat.cast_pos.mpr H.left)] using (h₁.add h₂).add h₃

theorem power_zero (α : ℝ) :
    orbit11Power k l m α u 0 = Real.exp ((1-α)*Real.log ((k:ℝ)+l+m)) := by
  have hk := H.left
  rw [orbit11Power,H.zero.1,H.zero.2.1,H.zero.2.2,← add_mul,← add_mul,
    equiprobablePower (by positivity)]

theorem scale_range (ha : 1 < α) (hs : Orbit11Scale k l m α h u d) :
    log k < h ∧ h < log ((k:ℝ)+l+m) := by
  have h₀ := H.power_strict ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1.le) hs.1
  have h₁ := H.power_strict ha (mem_Ici.mpr hs.1.le)
    (mem_Ici.mpr (hs.1.le.trans (lt_add_one d).le)) (lt_add_one d)
  have h₂ : orbit11Power k l m α u (d+1) ≤ exp ((1-α)*log k) := by
    apply ge_of_tendsto (H.power_limit ha)
    filter_upwards [eventually_ge_atTop (d+1)] with t ht
    have h₀ := hs.1.le.trans (lt_add_one d).le
    exact (H.power_strict ha).monotoneOn (mem_Ici.mpr h₀) (mem_Ici.mpr (h₀.trans ht)) ht
  rw [H.power_zero,hs.2] at h₀
  rw [hs.2] at h₁
  exact ⟨(profileTargetStrict ha).lt_iff_lt.mp (h₁.trans_le h₂),
    (profileTargetStrict ha).lt_iff_lt.mp h₀⟩

theorem scale_unique (ha : 1 < α) (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃! d, Orbit11Scale k l m α h u d := by
  have hx : orbit11Power k l m α u 0 < exp ((1-α)*h) := by
    rw [H.power_zero]
    exact profileTargetStrict ha hi
  have hy : exp ((1-α)*h) < exp ((1-α)*log k) := profileTargetStrict ha lo
  obtain ⟨b,hb,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((H.power_limit ha).eventually (Ioi_mem_nhds hy))).exists
  have hs : Icc 0 b ⊆ Ici (0:ℝ) := fun _ h => h.1
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hb ((H.power_cont ha).mono hs) ⟨hx.le,ht.le⟩
  have hd' : 0 < d := hd.1.lt_of_ne (fun e => hx.ne ((congrArg (orbit11Power k l m α u) e).trans he))
  exact ⟨d,⟨hd',he⟩,fun w hw => (H.power_strict ha).injOn (mem_Ici.mpr hw.1.le)
    (hs hd) (hw.2.trans he.symm)⟩

end Orbit11Shape

end Selection
