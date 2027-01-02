import Run18RootArcAnalytic

/-! Compact angle and scale windows for joint entropy and stationary equations. An entropy strictly below the uniform value excludes the origin. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def rootarc18K (k l m : ℕ) (α h : ℝ) : Set Upper17Plane :=
  (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*rankU (α-1))) ∩
    {z | upper17P k l m α z = exp ((1-α)*h) ∧ rootarc18F k l m α z = 0}

theorem rootarc18_compact (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (α h : ℝ) :
    IsCompact (rootarc18K k l m α h) := by
  have hp : Continuous (upper17P k l m α) :=
    continuous_iff_continuousAt.mpr fun z => (upper17_analyticP hk hl hm α z).continuousAt
  have hf : Continuous (rootarc18F k l m α) :=
    continuous_iff_continuousAt.mpr fun z => (rootarc18_analytic hk hl hm α z).continuousAt
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq hp continuous_const).inter (isClosed_eq hf continuous_const))

theorem rootarc18_front (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (hh : h < log ((k:ℝ)+l+m)) :
    rootarc18K k l m α h ⊆ upper17Window (upper17P k l m α) (rootarc18F k l m α)
      (exp ((1-α)*h)) 0 := by
  rintro ⟨t,d⟩ ⟨⟨ht,hd⟩,hp,hf⟩
  refine ⟨ht,hd.1.lt_of_ne ?_,hp,hf⟩
  intro e
  change 0 = d at e
  subst d
  have hs : Orbit11Shape k l m (1/2) := ⟨hk,hm,by norm_num,by norm_num⟩
  have h₀ : orbit11Power k l m α t 0 = orbit11Power k l m α (1/2) 0 := by
    simp [orbit11Power,orbit11A,orbit11B,orbit11C,orbit11J,orbit11D]
  change orbit11Power k l m α t 0 = _ at hp
  rw [h₀,hs.power_zero] at hp
  exact (profileTargetStrict ha hh).ne hp

end Selection
