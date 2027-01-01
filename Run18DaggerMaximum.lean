import Run18FloorExceptional

/-! Work with a maximum in ℕ. The adjoined element 1 implements
the convention when there is no exception. -/
noncomputable section
open Real Set
namespace Selection

def dagger18Set (b : ℝ) : Set ℕ := {r | r = 1 ∨
  ∃ (n : ℕ) (hn : NeZero n) (p : Fin n → ℝ) (h : ℝ),
    @Orbit11Opt n hn false (1+b) h p ∧ ¬smallEnd p ∧ (positiveSupport p).card = r}

def dagger18Size (b : ℝ) : ℕ := sSup (dagger18Set b)

variable {b : ℝ}

theorem dagger18_bdd (hb : 0 < b) : BddAbove (dagger18Set b) := by
  have ha : 1 < 1+b := by linarith only [hb]
  refine ⟨1+rankN (rankR (1+b-1)),?_⟩
  rintro r (rfl|⟨n,hn,p,h,hp,he,rfl⟩)
  · omega
  letI : NeZero n := hn
  exact (rank_min_law ha hp.1 hp.2.1 hp.2.2 he).1

theorem dagger18_max (hb : 0 < b) : IsGreatest (dagger18Set b) (dagger18Size b) :=
  ⟨Nat.sSup_mem ⟨1,Or.inl rfl⟩ (dagger18_bdd hb),fun _ hh => le_csSup (dagger18_bdd hb) hh⟩

theorem dagger18_one (hb : 0 < b) : 1 ≤ dagger18Size b :=
  (dagger18_max hb).2 (Or.inl rfl)

theorem dagger18_entropy (hb : 0 < b) : floor18Star b ≤ log (dagger18Size b) := by
  have ha : 1 < 1+b := by linarith only [hb]
  apply csSup_le (floor18_nonempty b)
  rintro h (rfl|⟨n,hn,p,hp,he⟩)
  · exact log_nonneg (by exact_mod_cast dagger18_one hb)
  letI : NeZero n := hn
  have hu : (positiveSupport p).card ≤ dagger18Size b :=
    (dagger18_max hb).2 (Or.inr ⟨n,hn,p,h,hp,he,rfl⟩)
  exact (hp.2.1.symm.trans_le (entropy_le_log_support hp.1 ha)).trans
    (log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) (Nat.cast_le.mpr hu))

end Selection
