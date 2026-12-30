import BackMap
import BackAnalytic
import ChordCurvature

/-! The pointwise criterion is imposed on the original gap variable.
Only scores below one of two explicit thresholds enter the test. -/
noncomputable section
open Real Set
namespace Selection

def profileRegion (C β W p₀ : ℝ) (M : ℝ) : Prop :=
  (β-β/W)*M^2 < C ∨ M^2 < C*(1/β + 2*p₀)

def profileBound (M : ℝ → ℝ) (C β W p₀ u : ℝ) : Prop :=
  ∀ s ∈ Icc 0 u, profileRegion C β W p₀ (M s) →
    M s * deriv (deriv M) s < 2 * (deriv M s)^2

variable {n : ℕ} {u c : Fin n → ℝ} {x y p q β C W p₀ : ℝ}

theorem profile_back_range (hu : Law u)
    (hx : 0 < x) (hy : 0 < y) (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (t : ℝ) (ht : t ∈ Icc (-p) q) :
    backMap u c x t ∈ Icc 0 (x+y) ∧ (t ≤ 0 → backMap u c x t ≤ x) := by
  have hc : Continuous (logGap (gaussianJ u c)) :=
    continuous_iff_continuousAt.mpr fun z => (gaussianLogGap_deriv hu c z).continuousAt
  have h0 := logGap_zero _ (gaussianJ_pos hu c 0)
  have hmem : t + logGap (gaussianJ u c) x ∈
      Icc (logGap (gaussianJ u c) 0) (logGap (gaussianJ u c) (x+y)) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (add_pos hx hy).le hc.continuousOn hmem
  rw [backMap_at hu c x t w he]
  exact ⟨hw,fun h => (backMap_strict hu c).le_iff_le.mp (he.trans_le (by linarith))⟩

theorem profile_chain (hu : Law u) (c : Fin n → ℝ) (a : ℝ → ℝ) (t : ℝ)
    (h : HasDerivAt a (1/gaussianM u c (a t)) t) :
    let M := gaussianM u c
    HasDerivAt (fun s => M (a s)) (deriv M (a t) / M (a t)) t ∧
    HasDerivAt (fun s => deriv M (a s)) (deriv (deriv M) (a t) / M (a t)) t := by
  obtain ⟨hm,hc⟩ := gaussianM_smooth hu c
  exact ⟨by simpa only [Function.comp_def, mul_one_div] using ((hm (a t)).hasDerivAt.comp t h),
    by simpa only [Function.comp_def, mul_one_div] using ((hc (a t)).hasDerivAt.comp t h)⟩

theorem profile_rate_deriv (hu : Law u) (c : Fin n → ℝ) (β : ℝ) (a : ℝ → ℝ) (t : ℝ)
    (h : HasDerivAt a (1/gaussianM u c (a t)) t) :
    let M := gaussianM u c
    HasDerivAt (fun s => β - deriv M (a s) / (M (a s))^2)
      ((2*(deriv M (a t))^2 - M (a t)*deriv (deriv M) (a t)) / (M (a t))^4) t := by
  obtain ⟨hN,hC⟩ := profile_chain hu c a t h
  exact Profiles.chordRate_deriv (N := fun z => gaussianM u c (a z))
    (C := fun z => deriv (gaussianM u c) (a z)) (β := β) (gaussianM_pos hu c _) hN hC

theorem profile_low_rate (hu : Law u) (hc : ∀ s ∈ Icc 0 (x+y), deriv (gaussianM u c) s < C)
    (hx : 0 < x) (hy : 0 < y) (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hb : profileBound (gaussianM u c) C β W p₀ (x+y)) :
    let M := gaussianM u c
    let a := backMap u c x
    let g := fun t => β - deriv M (a t) / (M (a t))^2
    ContinuousOn g (Icc (-p) q) ∧
      (∀ t ∈ Icc (-p) q, g t ≤ β) ∧
      (∀ t ∈ Icc (-p) q, g t < β/W → 0 < deriv g t) := by
  intro M a g
  have hd (t : ℝ) (ht : t ∈ Icc (-p) q) :=
    profile_rate_deriv hu c β a t (backMap_deriv hu c hx hy hl hr t ht)
  refine ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, ?_, ?_⟩
  · exact fun t _ => sub_le_self _ (div_nonneg (gaussianM_deriv_pos hu c (a t)).le (sq_nonneg _))
  intro t ht hg
  have hi : a t ∈ Icc 0 (x+y) := (profile_back_range hu hx hy hl hr t ht).1
  have hp : 0 < M (a t) := gaussianM_pos hu c _
  have htest : profileRegion C β W p₀ (M (a t)) := by
    left
    apply lt_trans _ (hc _ hi)
    exact (lt_div_iff₀ (sq_pos_of_pos hp)).mp (sub_lt_comm.mp hg)
  change 0 < deriv (fun z => β - deriv M (a z) / (M (a z))^2) t
  rw [(hd t ht).deriv]
  exact div_pos (sub_pos.mpr (hb _ hi htest)) (pow_pos hp 4)

end Selection
