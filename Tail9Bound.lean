import Wr9Ratio
import Cross9Sign
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def tail9U (v : ℝ) := v + 2*v^2 - 2*v^3 + 22*v^4 - 150*v^5
def tail9D (v : ℝ) := 1 + 4*v - 6*v^2 + 88*v^3 - 750*v^4
def tail9S (v : ℝ) := 80 - 2234*v + 6744*v^2 - 34036*v^3 + 142200*v^4 - 112500*v^5
def tail9H (v : ℝ) := -40 - 582*v + 708*v^2 + 3488*v^3 - 30736*v^4 + 116400*v^5 - 90000*v^6
def tail9E (t : ℝ) := tail9U (millsV t) - (millsL t)^2

theorem tail9_d (v : ℝ) : HasDerivAt tail9U (tail9D v) v := by
  have h := hasDerivAt_id' v
  convert (((h.add ((h.pow 2).const_mul 2)).sub ((h.pow 3).const_mul 2)).add
    ((h.pow 4).const_mul 22)).sub ((h.pow 5).const_mul 150) using 1
  unfold tail9D
  ring

theorem tail9_e (t : ℝ) : HasDerivAt tail9E
    (tail9D (millsV t) * (gaussianOmega t * millsQ t) - 2 * millsL t * millsV t) t := by
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using
    (((tail9_d _).comp t (millsV_deriv t)).sub ((millsL_deriv t).pow 2))

set_option maxHeartbeats 1400000
theorem tail9_drift (t : ℝ) :
    millsL t * deriv tail9E t =
      (2*millsV t-tail9D (millsV t)*(1-millsV t))*tail9E t +
      (millsV t)^5 * tail9S (millsV t) := by
  rw [(tail9_e t).deriv]
  have he : millsL t * gaussianOmega t = 1-millsV t := by unfold millsV;ring
  calc
    _ = tail9D (millsV t)*(millsL t*gaussianOmega t)*millsQ t -
          2*(millsL t)^2*millsV t := by ring
    _ = _ := by
      rw [he]
      unfold millsQ tail9E tail9U tail9D tail9S
      ring

theorem tail9_bound : ∀ᶠ t in atBot, 0 < tail9E t := by
  have hc : Continuous tail9U := by unfold tail9U;fun_prop
  have hl : Tendsto tail9E atBot (𝓝 0) := by
    have hs := (hc.continuousAt.tendsto.comp millsV_left_limit).sub (millsL_left_limit.pow 2)
    rw [show tail9U 0 = 0 by norm_num [tail9U],zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hs
    exact hs
  have hv : ∀ᶠ v in 𝓝 (0:ℝ), 2*v-tail9D v*(1-v)<0 ∧ 0<tail9S v := by
    have h1 : Continuous (fun v => 2*v-tail9D v*(1-v)) := by unfold tail9D;fun_prop
    have h2 : Continuous tail9S := by unfold tail9S;fun_prop
    exact (h1.continuousAt.eventually (gt_mem_nhds (by norm_num [tail9D] :
      2*(0:ℝ)-tail9D 0*(1-0)<0))).and (h2.continuousAt.eventually
        (lt_mem_nhds (by norm_num [tail9S] : 0<tail9S 0)))
  have he : ∀ᶠ t in atBot, tail9E t ≤ 0 → 0 < deriv tail9E t := by
    filter_upwards [millsV_left_limit.eventually hv] with t ht
    intro ht'
    apply pos_of_mul_pos_right _ (millsL_pos t).le
    rw [tail9_drift]
    exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos ht.1.le ht')
      (mul_pos (pow_pos (millsV_pos t) _) ht.2)
  obtain ⟨u,hu⟩ := eventually_atBot.mp he
  filter_upwards [eventually_le_atBot u] with t ht
  exact cross9_left (fun z => (tail9_e z).differentiableAt) hl he
    (fun z hz he' => hu z (hz.trans ht) he'.le)

end Selection
