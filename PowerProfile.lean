import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two scalar mass profiles

Here k is the number of entries other than the distinguished entry.
For a total of k+1 slots the distinguished mass a is allowed to be zero.
The left and right branches both contain the uniform law. All inequalities
are for real orders α > 1 and no numerical approximation is used.
-/
namespace Selection

noncomputable section

def powerProfile (k : ℕ) (α a : ℝ) : ℝ :=
  a ^ α + (k : ℝ) * ((1-a)/k)^α

variable {k : ℕ} {α h : ℝ}

theorem profileDerivative (hk : 0 < k) (hα : 1 < α) (a : ℝ) :
    HasDerivAt (powerProfile k α)
      (α * (a ^ (α-1) - ((1-a)/(k:ℝ)) ^ (α-1))) a := by
  have hn : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h1 := (hasDerivAt_id' a).rpow_const (Or.inr hα.le)
  have h2 := ((((hasDerivAt_id' a).const_sub 1).div_const (k:ℝ)).rpow_const
    (Or.inr hα.le)).const_mul (k:ℝ)
  unfold powerProfile
  convert h1.add h2 using 1
  field_simp
  ring

theorem profileContinuous (hk : 0 < k) (hα : 1 < α) :
    Continuous (powerProfile k α) := by
  exact continuous_iff_continuousAt.mpr fun a => (profileDerivative hk hα a).continuousAt

theorem leftProfileStrict (hk : 0 < k) (hα : 1 < α) :
    StrictAntiOn (powerProfile k α) (Set.Icc 0 (1/((k:ℝ)+1))) := by
  have hn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (profileContinuous hk hα).continuousOn ?_
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(profileDerivative hk hα x).deriv]
  have hs := (lt_div_iff₀ (show 0 < (k:ℝ)+1 by linarith)).mp hx.2
  have hlt : x < (1-x)/(k:ℝ) := (lt_div_iff₀ hn).mpr (by linarith)
  exact mul_neg_of_pos_of_neg (by linarith)
    (sub_neg.mpr (Real.rpow_lt_rpow hx.1.le hlt (sub_pos.mpr hα)))

theorem rightProfileStrict (hk : 0 < k) (hα : 1 < α) :
    StrictMonoOn (powerProfile k α) (Set.Icc (1/((k:ℝ)+1)) 1) := by
  have hn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (profileContinuous hk hα).continuousOn ?_
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(profileDerivative hk hα x).deriv]
  have hs := (div_lt_iff₀ (show 0 < (k:ℝ)+1 by linarith)).mp hx.1
  have hlt : (1-x)/(k:ℝ) < x := (div_lt_iff₀ hn).mpr (by linarith)
  exact mul_pos (by linarith)
    (sub_pos.mpr (Real.rpow_lt_rpow (div_pos (sub_pos.mpr hx.2) hn).le hlt (sub_pos.mpr hα)))

theorem equiprobablePower {s : ℝ} (hs : 0 < s) (α : ℝ) :
    s * (1/s) ^ α = Real.exp ((1-α)*Real.log s) := by
  rw [one_div, Real.inv_rpow hs.le, ← div_eq_mul_inv]
  calc
    s / s ^ α = s ^ (1-α) := by rw [Real.rpow_sub hs, Real.rpow_one]
    _ = Real.exp ((1-α)*Real.log s) := by rw [Real.rpow_def_of_pos hs, mul_comm]

theorem profileAtZero (hk : 0 < k) (hα : 1 < α) :
    powerProfile k α 0 = Real.exp ((1-α)*Real.log (k:ℝ)) := by
  unfold powerProfile
  rw [Real.zero_rpow (show α ≠ 0 by linarith), zero_add, sub_zero,
      equiprobablePower (Nat.cast_pos.mpr hk)]

theorem profileAtOne (k : ℕ) (hα : 1 < α) : powerProfile k α 1 = 1 := by
  unfold powerProfile
  rw [Real.one_rpow, sub_self, zero_div, Real.zero_rpow (show α ≠ 0 by linarith),
      mul_zero, add_zero]

theorem profileAtCenter (hk : 0 < k) (α : ℝ) :
    powerProfile k α (1/((k:ℝ)+1)) = Real.exp ((1-α)*Real.log ((k:ℝ)+1)) := by
  have hn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs : 0 < (k : ℝ)+1 := by linarith
  have he : (1-1/((k:ℝ)+1))/(k:ℝ) = 1/((k:ℝ)+1) := by
    field_simp
    ring
  unfold powerProfile
  rw [he, ← equiprobablePower hs]
  ring

theorem leftProfileUnique (hk : 0 < k) (hα : 1 < α)
    (hl : Real.log k ≤ h) (hu : h ≤ Real.log ((k:ℝ)+1)) :
    ∃! a : ℝ, a ∈ Set.Icc 0 (1/((k:ℝ)+1)) ∧
      powerProfile k α a = Real.exp ((1-α)*h) := by
  have hn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hi : 0 ≤ 1/((k:ℝ)+1) := (one_div_pos.mpr (by linarith : 0 < (k:ℝ)+1)).le
  have ht : Real.exp ((1-α)*h) ∈ Set.Icc
      (powerProfile k α (1/((k:ℝ)+1))) (powerProfile k α 0) := by
    rw [Set.mem_Icc, profileAtCenter hk, profileAtZero hk hα, Real.exp_le_exp, Real.exp_le_exp]
    exact ⟨mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr hα.le),
      mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hα.le)⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' hi (profileContinuous hk hα).continuousOn ht
  exact ⟨a, ⟨ha,he⟩, fun _ hc => (leftProfileStrict hk hα).injOn hc.1 ha (hc.2.trans he.symm)⟩

theorem rightProfileUnique (hk : 0 < k) (hα : 1 < α)
    (hl : 0 ≤ h) (hu : h ≤ Real.log ((k:ℝ)+1)) :
    ∃! a : ℝ, a ∈ Set.Icc (1/((k:ℝ)+1)) 1 ∧
      powerProfile k α a = Real.exp ((1-α)*h) := by
  have hn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hi : 1/((k:ℝ)+1) ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < (k:ℝ)+1)).mpr (by linarith)
  have ht : Real.exp ((1-α)*h) ∈ Set.Icc
      (powerProfile k α (1/((k:ℝ)+1))) (powerProfile k α 1) := by
    rw [Set.mem_Icc, profileAtCenter hk, profileAtOne k hα, Real.exp_le_exp,
        Real.exp_le_one_iff]
    exact ⟨mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr hα.le),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα.le) hl⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hi (profileContinuous hk hα).continuousOn ht
  exact ⟨a, ⟨ha,he⟩, fun _ hc => (rightProfileStrict hk hα).injOn hc.1 ha (hc.2.trans he.symm)⟩

theorem profileTargetStrict (hα : 1 < α) :
    StrictAnti (fun x : ℝ => Real.exp ((1-α)*x)) := by
  intro x y hxy
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (sub_neg.mpr hα))

theorem profileAtOneExp (k : ℕ) (hα : 1 < α) :
    powerProfile k α 1 = Real.exp ((1-α)*0) := by
  rw [profileAtOne k hα, mul_zero, Real.exp_zero]

theorem leftProfileInverseLt (hk : 0 < k) (hα : 1 < α) {a b g : ℝ}
    (ha : a ∈ Set.Icc 0 (1/((k:ℝ)+1))) (hb : b ∈ Set.Icc 0 (1/((k:ℝ)+1)))
    (ea : powerProfile k α a = Real.exp ((1-α)*h))
    (eb : powerProfile k α b = Real.exp ((1-α)*g)) :
    a < b ↔ h < g := by
  rw [← (leftProfileStrict hk hα).lt_iff_lt hb ha, ea, eb]
  exact (profileTargetStrict hα).lt_iff_lt

theorem rightProfileInverseLt (hk : 0 < k) (hα : 1 < α) {a b g : ℝ}
    (ha : a ∈ Set.Icc (1/((k:ℝ)+1)) 1) (hb : b ∈ Set.Icc (1/((k:ℝ)+1)) 1)
    (ea : powerProfile k α a = Real.exp ((1-α)*h))
    (eb : powerProfile k α b = Real.exp ((1-α)*g)) :
    a < b ↔ g < h := by
  rw [← (rightProfileStrict hk hα).lt_iff_lt ha hb, ea, eb]
  exact (profileTargetStrict hα).lt_iff_lt

theorem leftProfileInterior (hk : 0 < k) (hα : 1 < α)
    (hl : Real.log k < h) (hu : h < Real.log ((k:ℝ)+1)) :
    ∃! a : ℝ, a ∈ Set.Ioo 0 (1/((k:ℝ)+1)) ∧
      powerProfile k α a = Real.exp ((1-α)*h) := by
  obtain ⟨a,⟨ha,he⟩,hi⟩ := leftProfileUnique hk hα hl.le hu.le
  have h0 := (leftProfileInverseLt hk hα ⟨le_rfl, ha.1.trans ha.2⟩ ha
    (profileAtZero hk hα) he).mpr hl
  have hc := (leftProfileInverseLt hk hα ha ⟨ha.1.trans ha.2, le_rfl⟩
    he (profileAtCenter hk α)).mpr hu
  exact ⟨a, ⟨⟨h0,hc⟩,he⟩, fun b hb => hi b ⟨Set.Ioo_subset_Icc_self hb.1, hb.2⟩⟩

theorem rightProfileInterior (hk : 0 < k) (hα : 1 < α)
    (hl : 0 < h) (hu : h < Real.log ((k:ℝ)+1)) :
    ∃! a : ℝ, a ∈ Set.Ioo (1/((k:ℝ)+1)) 1 ∧
      powerProfile k α a = Real.exp ((1-α)*h) := by
  obtain ⟨a,⟨ha,he⟩,hi⟩ := rightProfileUnique hk hα hl.le hu.le
  have hc := (rightProfileInverseLt hk hα ⟨le_rfl, ha.1.trans ha.2⟩ ha
    (profileAtCenter hk α) he).mpr hu
  have h1 := (rightProfileInverseLt hk hα ha ⟨ha.1.trans ha.2, le_rfl⟩
    he (profileAtOneExp k hα)).mpr hl
  exact ⟨a, ⟨⟨hc,h1⟩,he⟩, fun b hb => hi b ⟨Set.Ioo_subset_Icc_self hb.1, hb.2⟩⟩

theorem leftProfileRange (hk : 0 < k) (hα : 1 < α) :
    (∃ a ∈ Set.Icc 0 (1/((k:ℝ)+1)), powerProfile k α a = Real.exp ((1-α)*h)) ↔
      h ∈ Set.Icc (Real.log k) (Real.log ((k:ℝ)+1)) := by
  constructor
  · rintro ⟨a,ha,he⟩
    have h0 := (leftProfileStrict hk hα).antitoneOn ⟨le_rfl, ha.1.trans ha.2⟩ ha ha.1
    have hc := (leftProfileStrict hk hα).antitoneOn ha ⟨ha.1.trans ha.2, le_rfl⟩ ha.2
    rw [he, profileAtZero hk hα] at h0
    rw [he, profileAtCenter hk] at hc
    exact ⟨(profileTargetStrict hα).le_iff_le.mp h0, (profileTargetStrict hα).le_iff_le.mp hc⟩
  · exact fun hh => (leftProfileUnique hk hα hh.1 hh.2).exists

theorem rightProfileRange (hk : 0 < k) (hα : 1 < α) :
    (∃ a ∈ Set.Icc (1/((k:ℝ)+1)) 1, powerProfile k α a = Real.exp ((1-α)*h)) ↔
      h ∈ Set.Icc 0 (Real.log ((k:ℝ)+1)) := by
  constructor
  · rintro ⟨a,ha,he⟩
    have h1 := (rightProfileStrict hk hα).monotoneOn ha ⟨ha.1.trans ha.2, le_rfl⟩ ha.2
    have hc := (rightProfileStrict hk hα).monotoneOn ⟨le_rfl, ha.1.trans ha.2⟩ ha ha.1
    rw [he, profileAtOneExp k hα] at h1
    rw [he, profileAtCenter hk] at hc
    exact ⟨(profileTargetStrict hα).le_iff_le.mp h1, (profileTargetStrict hα).le_iff_le.mp hc⟩
  · exact fun hh => (rightProfileUnique hk hα hh.1 hh.2).exists

end

end Selection
