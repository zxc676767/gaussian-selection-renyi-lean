import Run18PhaseVertexUnique
import Run18PhaseVertexLimits

/-! All three group limits exist. Passing to the limit in the constraints identifies the surviving pair, including its order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory
variable {r : ℕ}

theorem phasevertex18_power_limit (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ)) :
    ∃ a b, Tendsto (phasevertex18A k l m α h) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (phasevertex18B k l m α h) (𝓝[>] 0) (𝓝 b) ∧
      PhaseVertex18Pair k l α h a b := by
  obtain ⟨a,hA⟩ := phasevertex18_first ha hk hl hm lo hi
  have hC := phasevertex18_last ha hk hl hm lo hi hh
  have hL : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  let b := (1-(k:ℝ)*a)/l
  have S (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have hB : Tendsto (phasevertex18B k l m α h) (𝓝[>] 0) (𝓝 b) := by
    have hp := (((hA.const_mul (k:ℝ)).const_sub 1).sub (hC.const_mul (m:ℝ))).div_const (l:ℝ)
    rw [mul_zero,sub_zero] at hp
    apply hp.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    apply (div_eq_iff hL.ne').mpr
    unfold phasevertex18A phasevertex18B phasevertex18C
    linarith only [(S u hu).total (orbit11Radius k l m α h u)]
  have hb : 0 ≤ b := by
    apply ge_of_tendsto hB
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    obtain ⟨hc,hb,_⟩ := (S u hu).ordered ((S u hu).scale ha lo hi).1
    exact (hc.trans hb).le
  have ht : b ≤ a := by
    apply le_of_tendsto_of_tendsto hB hA
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact ((S u hu).ordered ((S u hu).scale ha lo hi).1).2.2.le
  refine ⟨a,b,hA,hB,hb,ht,?_,?_⟩
  · have he : b*l = 1-(k:ℝ)*a := div_mul_cancel₀ _ hL.ne'
    linarith
  have hc : Continuous (fun x : ℝ => x^α) := continuous_id.rpow_const
    (fun _ => Or.inr (zero_lt_one.trans ha).le)
  have hel := ((((hc.tendsto a).comp hA).const_mul (k:ℝ)).add
    (((hc.tendsto b).comp hB).const_mul (l:ℝ))).add
    (((hc.tendsto 0).comp hC).const_mul (m:ℝ))
  simp only [Real.zero_rpow (zero_lt_one.trans ha).ne',mul_zero,add_zero] at hel
  apply tendsto_nhds_unique hel
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  exact ((S u hu).scale ha lo hi).2.symm

end Selection
