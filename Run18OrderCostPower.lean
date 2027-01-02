import Run18TwinInverseResult

/-! At fixed entropy and offset the residual of the scale equation depends continuously on the order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}

def ordercost18E (k m : ℕ) (h d α : ℝ) :=
  orbit11Power k 0 m α (1/2) d - exp ((1-α)*h)

theorem ordercost18_power (hk : 0 < k) (h d α : ℝ) :
    ContinuousAt (ordercost18E k m h d) α := by
  have hp (z : ℝ) (hz : 0 < z) : ContinuousAt (fun t : ℝ => z^t) α :=
    continuousAt_const.rpow continuousAt_id (Or.inl hz.ne')
  have h₁ : 0 < orbit11A k 0 m (1/2) d := upper17_mass hk _ _ _ _ _
  have h₂ : 0 < orbit11C k 0 m (1/2) d := upper17_mass hk _ _ _ _ _
  unfold ordercost18E orbit11Power
  simp only [Nat.cast_zero,zero_mul,add_zero]
  exact ((continuousAt_const.mul (hp _ h₁)).add (continuousAt_const.mul (hp _ h₂))).sub
    (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).rexp)

theorem ordercost18_root (hk : 0 < k) (hm : 0 < m)
    (hh : h ∈ Ioo (log k) (log ((k:ℝ)+m))) (ha : 1 < α) :
    let d := orbit11Direct k 0 m α h (1/2)
    0 < d ∧ ordercost18E k m h d α = 0 := by
  obtain ⟨t,ht,rfl⟩ := twininverse18_exists hk hm ha hh
  dsimp only
  rw [orbit11_direct_scale (twinlevel18_shape hk hm) ha (twinlevel18_scale hk hm ha ht)]
  exact ⟨ht,sub_eq_zero.mpr (twinlevel18_scale hk hm ha ht).2⟩

theorem ordercost18_strict (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (h : ℝ) :
    StrictMonoOn (fun d => ordercost18E k m h d α) (Ici 0) := by
  intro x hx y hy he
  exact sub_lt_sub_right ((twinlevel18_shape hk hm).power_strict ha hx hy he) _

end Selection
