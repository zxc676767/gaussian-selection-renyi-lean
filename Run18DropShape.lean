import Run18LawProfile
import Run18RareResult

/-! Sharp deterministic upper bound on a downward change of the
leading support exponent, with the ambient cap in place. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def drop18L (T : ℝ) := min T dagger18Z - min T floor18Z

variable {a b c d e T : ℝ}

theorem drop18_nonneg (t : ℝ) : 0 ≤ drop18L t :=
  sub_nonneg.mpr (min_le_min le_rfl dagger18_point.bounds.1.le)

theorem drop18_top (hd : 0 ≤ d) : crest18U d ≤ dagger18Z := by
  rcases le_total d (floor18Z/2) with h|h
  · exact (crest18_root ⟨hd,h⟩).bounds.2
  rw [crest18_end h]
  have hz := dagger18_point.bounds.1.le
  exact max_le ((sub_le_self _ hd).trans hz) (floor18_z_pos.le.trans hz)

theorem drop18_shape (he : 0 ≤ e) (hd : e ≤ d) :
    crest18U d ≤ crest18U e ∨ floor18Z ≤ crest18U e := by
  rcases le_total e rare18D with h|h
  · right
    rw [←crest18_zero]
    exact crest18_up.monotoneOn ⟨le_rfl,he.trans h⟩ ⟨he,h⟩ he
  left
  rcases le_total d floor18Z with hl|hl
  · exact crest18_down.antitoneOn ⟨h,hd.trans hl⟩ ⟨h.trans hd,hl⟩ hd
  rw [law18_shape.2.2.2.2.2 d hl]
  exact crest18_nonneg he

theorem drop18_leading (ht : a ≤ c) (he : 0 ≤ e) (hd : e ≤ d) :
    min T (max a (crest18U d)) - min T (max c (crest18U e)) ≤ drop18L T := by
  by_cases hw : max a (crest18U d) ≤ max c (crest18U e)
  · exact (sub_nonpos.mpr (min_le_min le_rfl hw)).trans (drop18_nonneg T)
  have hz := (drop18_shape he hd).resolve_left (fun h => hw (max_le_max ht h))
  have hh := (lt_max_iff.mp (lt_of_not_ge hw)).resolve_left (not_lt.mpr (ht.trans (le_max_left _ _)))
  have ha := (le_max_left _ _).trans hh.le
  rw [max_eq_right (ht.trans ha)]
  exact sub_le_sub (min_le_min le_rfl (drop18_top (he.trans hd)))
    (min_le_min le_rfl (hz.trans (le_max_right _ _)))

end Selection
