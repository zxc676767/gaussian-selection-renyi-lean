import GaussianLevels
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Fixed lower bounds below the derivatives and a uniform positive
secant estimate across a repeated positive mass. -/
noncomputable section
open scoped Topology
open Real Filter Set
namespace Selection

theorem max_slope_room {A B T : ℝ} (ha : 0 < A) (hT : 0 < T) (h : 1 < T*(A*B)) :
    ∃ L D : ℝ, 0 < L ∧ L < B ∧ 0 < D ∧ D < A ∧ 1 < T*(D*L) := by
  have ht := mul_pos hT ha
  have hB : 1/(T*A) < B := (div_lt_iff₀ ht).mpr (by linarith only [h])
  obtain ⟨L,hL,hLB⟩ := exists_between hB
  have hL' := (one_div_pos.mpr ht).trans hL
  have hT' := mul_pos hT hL'
  have hA : 1/(T*L) < A :=
    (div_lt_iff₀ hT').mpr (by linarith only [(div_lt_iff₀ ht).mp hL])
  obtain ⟨D,hD,hDA⟩ := exists_between hA
  exact ⟨L,D,hL',hLB,(one_div_pos.mpr hT').trans hD,hDA,
    by linarith only [(div_lt_iff₀ hT').mp hD]⟩

theorem max_slope_power {x β D : ℝ} (hx : 0 < x) (hD : D < β*x^(β-1)) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ ∀ y z : ℝ, a < y → y < z → z < b →
      D*(z-y) < z^β-y^β := by
  have hc : ContinuousAt (fun t : ℝ => β*t^(β-1)) x :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))
  have hh : ∀ᶠ t in 𝓝 x, 0 < t ∧ D < β*t^(β-1) :=
    (show ∀ᶠ t in 𝓝 x, 0 < t from lt_mem_nhds hx).and (hc.eventually (lt_mem_nhds hD))
  obtain ⟨a,b,hx',hd⟩ := hh.exists_Ioo_subset
  refine ⟨a,b,hx',?_⟩
  intro y z hy hyz hz
  have ht (t) (h : t ∈ Icc y z) : 0 < t ∧ D < β*t^(β-1) :=
    hd ⟨hy.trans_le h.1,h.2.trans_lt hz⟩
  have hder (t) (h : t ∈ Icc y z) :
      HasDerivAt (fun s => s^β) (β*t^(β-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (ht t h).1.ne')
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope (fun s => s^β) (fun s => β*s^(β-1)) hyz
    (fun s h => (hder s h).continuousAt.continuousWithinAt)
    (fun s h => hder s (Ioo_subset_Icc_self h))
  exact (lt_div_iff₀ (sub_pos.mpr hyz)).mp
    ((ht t (Ioo_subset_Icc_self ht')).2.trans_eq he)

theorem max_slope_cross {du dv dU gap price D L : ℝ}
    (hv : 0 < dv) (hp : 0 < price) (hD : 0 < D)
    (hL : L*dv < du) (hd : D*du < dU) (he : gap < price*(D*L)) :
    dv*gap < price*dU := by
  calc
    _ < dv*(price*(D*L)) := mul_lt_mul_of_pos_left he hv
    _ = price*(D*(L*dv)) := by ring
    _ < _ := mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_left hL hD).trans hd) hp

end Selection
