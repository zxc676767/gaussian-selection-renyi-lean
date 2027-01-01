import Run18ForcedUniform

/-! First success and the beginning of permanent success have the
same logarithmic scale. The family of tests may vary with b. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℝ}

def Forced18Limit (c : ℝ) (S : ℝ → Set ℕ) :=
  (∀ᶠ b in 𝓝[>] (0:ℝ), IsLeast (S b) (sInf (S b))) ∧
    Tendsto (fun b : ℝ => 2*b*log (sInf (S b) : ℕ)) (𝓝[>] 0) (𝓝 (floor18Z+c))

theorem forced18_limit (hc : 0 < c) (hu : c < dagger18Z-floor18Z)
    {S : ℝ → Set ℕ} (hs : ∀ b > 0, Forced18Range b c (S b)) : Forced18Limit c S := by
  let η := min c (dagger18Z-floor18Z-c)
  have he : 0 < η := lt_min hc (sub_pos.mpr hu)
  have ht : c ∈ Icc η (dagger18Z-floor18Z-η) :=
    ⟨min_le_left _ _,le_sub_comm.mpr (min_le_right _ _)⟩
  constructor
  · filter_upwards [self_mem_nhdsWithin,forced18_uniform he zero_lt_one] with b hb h
    exact (h c ht _ (hs b hb)).1
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,forced18_uniform he hδ] with b hb h
  rw [Real.dist_eq]
  exact (h c ht _ (hs b hb)).2

theorem forced18_all (hc : 0 < c) (hu : c < dagger18Z-floor18Z)
    (s : Bool) :
    Forced18Limit c (fun b => forced18Dims s b c) ∧
    Forced18Limit c (fun b => forced18Tail (forced18Dims s b c)) ∧
    Forced18Limit c (fun b => forced18Fixed b c) ∧
    Forced18Limit c (fun b => forced18Tail (forced18Fixed b c)) ∧
    Forced18Limit c (fun b => forced18Tail (drop18Dims b c)) :=
  ⟨forced18_limit hc hu (fun _ hb => forced18_valid hb c s),
   forced18_limit hc hu (fun _ hb => (forced18_valid hb c s).permanent),
   forced18_limit hc hu (fun _ hb => forced18_fixed hb c),
   forced18_limit hc hu (fun _ hb => (forced18_fixed hb c).permanent),
   forced18_limit hc hu (fun _ hb => (forced18_possible hb c).permanent)⟩

end Selection
