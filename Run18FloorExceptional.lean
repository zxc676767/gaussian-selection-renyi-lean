import Run18FloorTarget
import Rank8Global

/-! The supremum includes zero, giving the intended convention for an
empty exceptional set. -/
noncomputable section
open Real Set
namespace Selection

def Floor18Bad (b h : ℝ) : Prop :=
  ∃ (n : ℕ) (hn : NeZero n) (p : Fin n → ℝ),
    @Orbit11Opt n hn false (1+b) h p ∧ ¬smallEnd p

def floor18Set (b : ℝ) := {h : ℝ | h = 0 ∨ Floor18Bad b h}
def floor18Star (b : ℝ) := sSup (floor18Set b)

variable {b h : ℝ}

theorem floor18_nonempty (b : ℝ) : (floor18Set b).Nonempty := ⟨0,Or.inl rfl⟩

theorem floor18_bounded (hb : 0 < b) : BddAbove (floor18Set b) := by
  have ha : 1 < 1+b := by linarith only [hb]
  let N := 1 + rankN (rankR (1+b-1))
  have hN : 1 ≤ N := by unfold N; omega
  refine ⟨log N,?_⟩
  rintro h (rfl|⟨n,hn,p,hp,hh⟩)
  · exact log_nonneg (by exact_mod_cast hN)
  letI : NeZero n := hn
  have hr : (positiveSupport p).card ≤ N :=
    (rank_min_law ha hp.1 hp.2.1 hp.2.2 hh).1
  exact (hp.2.1.symm.trans_le (entropy_le_log_support hp.1 ha)).trans
    (log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) (by exact_mod_cast hr))

theorem floor18_le_star (hb : 0 < b) (hh : Floor18Bad b h) : h ≤ floor18Star b :=
  le_csSup (floor18_bounded hb) (show h ∈ floor18Set b from Or.inr hh)

theorem floor18_star_nonneg (hb : 0 < b) : 0 ≤ floor18Star b :=
  le_csSup (floor18_bounded hb) (show (0:ℝ) ∈ floor18Set b from Or.inl rfl)

end Selection
