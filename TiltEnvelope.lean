import LongWindow
import MillsShift

/-! The four-factor Gaussian envelope. Use the subtype for the
infimum over a half-line in the conditionally complete real order.
A nested infimum over membership proofs would insert empty infima
for every negative parameter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def tiltPair (v b : ℝ) :=
  (2*gaussianOmega (v-b)+2*gaussianOmega (v+2*b))/gaussianOmega v

def tiltEnv (v : ℝ) :=
  ⨅ b : Set.Ici (0:ℝ), tiltPair v b

theorem tiltEnv_le (v : ℝ) {b : ℝ} (hb : 0 ≤ b) : tiltEnv v ≤ tiltPair v b := by
  apply ciInf_set_le (f := tiltPair v) (s := Set.Ici 0) _ (mem_Ici.mpr hb)
  refine ⟨0,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact (div_pos (add_pos (mul_pos (by norm_num) (gaussianOmega_pos _))
    (mul_pos (by norm_num) (gaussianOmega_pos _))) (gaussianOmega_pos _)).le

theorem le_tiltEnv {v a : ℝ} (h : ∀ b : ℝ, 0 ≤ b → a ≤ tiltPair v b) :
    a ≤ tiltEnv v := by
  haveI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,mem_Ici.mpr le_rfl⟩⟩
  exact le_ciInf (fun b : Set.Ici (0:ℝ) => h b.val b.property)

theorem tiltEnv_three (v : ℝ) : 3 ≤ tiltEnv v := by
  apply le_tiltEnv
  intro b _
  rw [tiltPair,le_div_iff₀ (gaussianOmega_pos _)]
  linarith only [long_omega_tangent v (v-b), long_omega_tangent v (v+2*b),
    gaussianOmega_pos (v+2*b)]

theorem tiltEnv_left_bound {v : ℝ} (hv : v < 0) :
    tiltEnv v ≤ 3 + 2 * gaussianOmega 0 / (-v) := by
  have hL := millsL_strict (show v - (-v/2) < v by linarith)
  have hp := millsL_pos v
  unfold millsL at hL hp
  apply (tiltEnv_le v (show 0 ≤ -v/2 by linarith)).trans
  rw [tiltPair, show v+2*(-v/2) = 0 by ring,add_div]
  apply add_le_add
  · rw [div_le_iff₀ (gaussianOmega_pos v)]
    linarith
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (gaussianOmega_pos _).le)
    (neg_pos.mpr hv) (by linarith)

theorem tiltEnv_bot : Tendsto tiltEnv atBot (𝓝 3) := by
  have he : Tendsto (fun v : ℝ => (-v)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  have hs : Tendsto (fun v : ℝ => 3 + 2 * gaussianOmega 0 / (-v)) atBot (𝓝 3) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      (he.const_mul (2*gaussianOmega 0)).const_add 3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall tiltEnv_three)
    ((eventually_lt_atBot 0).mono fun _ hv => tiltEnv_left_bound hv)

end Selection
