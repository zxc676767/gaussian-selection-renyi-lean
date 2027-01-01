import Run18LawPlan
import Run18FloorProfiles

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t D T : ℝ}

theorem Law18Plan.finite [l.NeBot] (s : Law18Plan l b h p D t)
    (hu : Tendsto (fun i => floor18U (n i) (b i)) l (𝓝 T)) :
    Tendsto (fun i => floor18U (positiveSupport (p i)).card (b i)) l
      (𝓝 (min T (max t (crest18U D)))) := by
  have hc : t ≤ T := le_of_tendsto_of_tendsto s.scale hu (s.bopt.mono fun _ hi =>
    (apex18_basic hi.1 hi.2).1.trans (apex18_basic hi.1 hi.2).2)
  rcases s.dpos.eq_or_lt with hd|hd
  · subst D
    rw [crest18_zero]
    rcases s.tpos.eq_or_lt with ht|ht
    · subst t
      rw [max_eq_right floor18_z_pos.le,min_comm]
      exact (gini18_match s.opt s.order s.depth s.scale
        ((tendsto_const_nhds (x := floor18Z)).min hu) (le_min floor18_z_pos.le hc)).1
    exact (floor18_finite s.bopt (rare18_zero.comp s.order) s.scale hu ht hc).2.1
  rw [s.split hd,max_eq_right (crest18_nonneg hd.le)]
  exact (crest18_finite s.opt s.order s.depth hd hu).1

theorem Law18Plan.infinite [l.NeBot] (s : Law18Plan l b h p D t)
    (hu : Tendsto (fun i => floor18U (n i) (b i)) l atTop) :
    Tendsto (fun i => floor18U (positiveSupport (p i)).card (b i)) l
      (𝓝 (max t (crest18U D))) := by
  rcases s.dpos.eq_or_lt with hd|hd
  · subst D
    rw [crest18_zero]
    rcases s.tpos.eq_or_lt with ht|ht
    · subst t
      rw [max_eq_right floor18_z_pos.le]
      exact (gini18_match s.opt s.order s.depth s.scale
        ((race18_unbound hu).trial floor18Z floor18_z_pos.le).2 floor18_z_pos.le).1
    exact (floor18_infinite s.bopt (rare18_zero.comp s.order) s.scale hu ht).2.1
  rw [s.split hd,max_eq_right (crest18_nonneg hd.le)]
  exact (crest18_infinite s.opt s.order s.depth hd hu).1

end Selection
