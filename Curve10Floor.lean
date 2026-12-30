import Curve9Crest
import Short9Floor
import Short9Axis
import MomentShortNumeric

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h x : ℝ}

theorem curve10_fade {l : ℝ} (hl : 5.2 ≤ l) (t : ℝ) :
    1-millsV t ≤ 0.12+0.1*(millsL t-l)^2 := by
  rcases le_total t 2 with ht|ht
  · have he : millsL t ≤ 2.1 := by
      have h := millsL_strict.monotone ht
      unfold millsL at h ⊢
      linarith only [h,moment_short_two]
    linarith only [sq_nonneg (millsL t-l+3.1),he,hl,millsV_pos t]
  have h1 : 0.88 ≤ millsV 2 := by
    have h2 : millsL 2 ≤ 2.1 := by unfold millsL;linarith only [moment_short_two]
    unfold millsV
    linarith only [mul_le_mul moment_short_two.le h2 (millsL_pos _).le (by norm_num)]
  linarith only [h1,moment_v_mono ht,sq_nonneg (millsL t-l)]

theorem curve10_flat (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 5.9 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x) :
    0.54 ≤ deriv (gaussianM p v) x := by
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap8_five_mode hp hv ht hx (by linarith only [hm]) hy hz0 hz
  have hs := gap8_mid_square (r:=1) (d:=0.73) (k:=3.25) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hm,hd])
  have hb := hs.scale (show (0:ℝ) ≤ 0.34 by norm_num)
  have he := ((gap8_value_quad hp v x).add ((gap8_value_ell hp v x).scale (-2*millsL z))).add
    (gap8_value hp v x ((millsL z)^2+0.54))
  have hval := fun hc => Gap8Bound.value hc hp ht hx he
  have hl : 5.2 ≤ millsL z := by linarith only [hm,hd]
  have h := hval (hb.mono (by
    intro t
    dsimp only [millsQ]
    linarith only [curve10_fade hl t,sq_nonneg (millsL t-millsL z)]))
  linarith only [h,sq_nonneg (gaussianM p v x-millsL z)]

theorem PriceSolution.curve10_floor (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb : α-1 ≤ 1/100) (hx : 0 < x)
    (hz : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x = 0) :
    5.9 ≤ gaussianM p v x ∧ (5/4 ≤ gaussianM p v x-x → 7.3 ≤ gaussianM p v x) := by
  let m := gaussianM p v x
  let β := α-1
  have hm : 0 < m := gaussianM_pos hs.law v _
  have hp : 0 < β := sub_pos.mpr ha
  have hc := hs.short9_amp_critical ha (Or.inl (by linarith only [hb])) x hx hz
  have hstep {a b : ℝ} (ha : 1/100*a^2 ≤ b)
      (hl : b ≤ β*m^2) : a ≤ m := by
    by_contra! hh
    have h₁ := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hh hm.le (show (2:ℕ) ≠ 0 by decide)) hp
    change β ≤ 1/100 at hb
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_right hb (sq_nonneg a)).trans (ha.trans hl)) h₁
  have h3 : 3.14 ≤ m := hstep (b := 1/10) (by norm_num)
    ((hs.near_curvature hx.le).trans hc.le)
  have h4 : 4.1 ≤ m := hstep (b := 1/4) (by norm_num)
    ((hs.gap8_quarter hx.le h3).trans hc.le)
  have h9 : 5.9 ≤ m := hstep (b := 5/14) (by norm_num)
    ((hs.gap9_high hx.le h4).trans hc.le)
  refine ⟨h9,fun hd => ?_⟩
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hflat := curve10_flat hs.law (fun i hi => (hv i hi).1) hs.top hx.le h9 hd
  exact hstep (b := 0.54) (by norm_num) (hflat.trans hc.le)

end Selection
