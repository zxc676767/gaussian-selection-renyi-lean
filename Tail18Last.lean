import Tail18Shape

/-! In the top entropy band the same sharp deletion bound forces every
atom into the curvature window. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {a h D : ℝ}

structure Tail18Last (n : ℕ) (a h D : ℝ) : Prop where
  dim : 1 < n
  order : 1 < a
  scale : (a-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10
  small : (n:ℝ)*exp (-D) < 1
  level : tail18Level (n-1) 1 a (exp (-D)) ≤ h
  upper : h < log n

theorem Tail18Last.window (H : Tail18Last n a h D) (hp : Law p)
    (he : entropy a p = h) : Full18Window p a D := by
  have hn := H.dim
  have hc := tail18_count hp H.order (by omega : 0 < n-1) (by decide : 0 < (1:ℕ))
    (by omega) (exp_pos (-D)) H.small (H.level.trans_eq he.symm)
  refine ⟨H.order,H.scale,?_⟩
  intro i
  by_contra! ht
  have hi := Finset.card_pos.mpr (show (Finset.univ.filter (fun j => p j < exp (-D))).Nonempty
    from ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩)
  omega

theorem Tail18Last.feasible (H : Tail18Last n a h D) : h ∈ Icc 0 (log n) := by
  have hn := H.dim
  have hl : 0 < n-1 := by omega
  have hr := tail18_range hl (by decide : 0 < (1:ℕ)) H.order (exp_pos (-D))
    (by rw [← Nat.cast_add,show n-1+1=n by omega];exact H.small)
  exact ⟨(log_nonneg (by exact_mod_cast hl)).trans (hr.1.le.trans H.level),H.upper.le⟩

variable [NeZero n]

theorem Tail18Last.large (H : Tail18Last n a h D) (ho : Orbit11Opt false a h p) :
    TwoPattern p 1 (n-1) := by
  have hw := H.window ho.1 ho.2.1
  have hm := hw.min_shape ho.1 ho.2.1 ho.2.2
  obtain ⟨k,l,_,_,hn,hk,ht⟩ := near_orbit_pattern true H.order ho.1 hw.full hm.1
    (ho.2.1.trans_lt H.upper).ne hm.2
  change k = 1 at hk
  rwa [hk,show l = n-1 by omega] at ht

theorem Tail18Last.small_orbit (H : Tail18Last n a h D) (ho : Orbit11Opt true a h p) :
    TwoPattern p (n-1) 1 := by
  have hw := H.window ho.1 ho.2.1
  have hm := hw.max_shape ho.1 ho.2.1 ho.2.2
  obtain ⟨k,l,_,_,hn,hl,ht⟩ := near_orbit_pattern false H.order ho.1 hw.full hm.1
    (ho.2.1.trans_lt H.upper).ne hm.2
  change l = 1 at hl
  rwa [hl,show k = n-1 by omega] at ht

end Selection

