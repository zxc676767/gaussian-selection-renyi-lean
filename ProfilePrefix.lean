import ProfileRate

/-! A negative initial rate bounds the initial squared score. Integrating
the curvature cap controls the full short prefix. -/
noncomputable section
open Set Real
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {x y p q β C W p₀ : ℝ}

theorem profile_square_growth (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hc : ∀ s ∈ Icc 0 (x+y), deriv (gaussianM u c) s < C) :
    (gaussianM u c x)^2 - (gaussianM u c 0)^2 <
      2 * C * logGap (gaussianJ u c) x := by
  let M := gaussianM u c
  let K := logGap (gaussianJ u c)
  let G := fun s => (M s)^2 - 2*C*K s
  have hd (s : ℝ) : HasDerivAt G
      (2*M s*deriv M s - 2*C*M s) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((((gaussianM_smooth hu c).1 s).hasDerivAt.pow 2).sub
        ((gaussianLogGap_deriv hu c s).const_mul (2*C)))
  have ha : StrictAntiOn G (Icc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hlt : deriv M t < C := hc t ⟨ht.1.le,ht.2.le.trans (le_add_of_nonneg_right hy.le)⟩
    have hm : 0 < M t := gaussianM_pos hu c _
    rw [(hd t).deriv]
    linarith only [mul_lt_mul_of_pos_left hlt hm]
  have he := ha (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  unfold G M K at he
  rw [logGap_zero _ (gaussianJ_pos hu c 0),mul_zero,sub_zero] at he
  linarith only [he]

theorem profile_prefix_cap (hu : Law u) (hx : 0 < x) (hy : 0 < y) (hβ : 0 < β)
    (hc : ∀ s ∈ Icc 0 (x+y), deriv (gaussianM u c) s < C)
    (hl : logGap (gaussianJ u c) x = p)
    (hg : β - deriv (gaussianM u c) 0 / (gaussianM u c 0)^2 < 0)
    (hsmall : p ≤ p₀) :
    (gaussianM u c x)^2 < C*(1/β + 2*p₀) := by
  have hcap := hc 0 (left_mem_Icc.mpr (add_pos hx hy).le)
  have hC := (gaussianM_deriv_pos hu c 0).trans hcap
  have hinit : (gaussianM u c 0)^2 < C/β := by
    rw [lt_div_iff₀ hβ,mul_comm]
    exact ((lt_div_iff₀ (sq_pos_of_pos (gaussianM_pos hu c 0))).mp (sub_neg.mp hg)).trans hcap
  have he := profile_square_growth hu hx hy hc
  rw [hl] at he
  rw [mul_add,mul_one_div]
  linarith only [hinit,he,mul_le_mul_of_nonneg_left hsmall hC.le]

theorem profile_prefix_convex (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (hβ : 0 < β)
    (hc : ∀ s ∈ Icc 0 (x+y), deriv (gaussianM u c) s < C)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hg : β - deriv (gaussianM u c) 0 / (gaussianM u c 0)^2 < 0)
    (hb : profileBound (gaussianM u c) C β W p₀ (x+y))
    (hsmall : p ≤ p₀) :
    ConvexOn ℝ (Icc (-p) 0) (scoreCurve u c β x (backMap u c x)) := by
  let M := gaussianM u c
  let a := backMap u c x
  have hsub : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc_right hq.le
  have hd (t : ℝ) (ht : t ∈ Icc (-p) 0) :=
    profile_chain hu c a t (backMap_deriv hu c hx hy hl hr t (hsub ht))
  have hm := profile_prefix_cap hu hx hy hβ hc hl hg hsmall
  apply Profiles.chordProfile_convex (N := fun t => M (a t))
    (C := fun t => deriv M (a t)) (β := β) (gaussianM_pos hu c x)
    (fun _ _ => gaussianM_pos hu c _) (fun t ht => (hd t ht).1)
  intro t ht
  have ha := profile_back_range hu hx hy hl hr t (hsub ht)
  have hle : M (a t) ≤ M x := (gaussianM_increasing hu c).monotone (ha.2 ht.2)
  have hb' := (pow_le_pow_left₀ (gaussianM_pos hu c _).le hle 2).trans_lt hm
  exact ⟨_,(hd t ht).2,(hb _ ha.1 (Or.inr hb')).le⟩

end Selection
