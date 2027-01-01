import Run18AtlasScore
import Run18BarrierTail

/-! The intrinsic support cutoff counts only support sizes that actually
exceed the entropy lower bound. The adjoined one covers the empty case. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open ProbabilityTheory

def atlas18Set (b : ℝ) : Set ℕ := {r | r = 1 ∨
    ∃ (n : ℕ) (h : ℝ), List12Win n (1+b) h r ∧ ⌈exp h⌉₊ < r}

def atlas18Base (b : ℝ) := sSup (atlas18Set b)

variable {b : ℝ}

theorem atlas18_density (b : ℝ) :
    atlas18R b = 1 + ⌈atlas18V b / gaussianPDFReal 0 1 (atlas18V b)⌉₊ := by
  rw [atlas18R,atlas18Size,barrier18_pdf,barrier18C,neg_div,exp_neg,
    div_eq_mul_inv (atlas18V b),mul_inv,inv_inv,inv_inv,mul_assoc]

theorem atlas18_subset (hb : 0 < b) : atlas18Set b ⊆ dagger18Set b := by
  rintro r (he|⟨n,h,hr,hl⟩)
  · exact Or.inl he
  have hn : NeZero n := ⟨by have := hr.1.2.1;have := hr.1.1;omega⟩
  have ha : 1 < 1+b := by linarith only [hb]
  obtain ⟨p,hp,hs⟩ := (list12_win_iff ha).mp hr
  exact Or.inr ⟨n,hn,p,h,hp,fun he =>
    hl.ne ((smallEnd_support ha hp.1 hp.2.1 he).symm.trans hs),hs⟩

theorem atlas18_greatest (hb : 0 < b) : IsGreatest (atlas18Set b) (atlas18Base b) :=
  ⟨Nat.sSup_mem ⟨1,Or.inl rfl⟩ ((dagger18_bdd hb).mono (atlas18_subset hb)),
    fun _ h => le_csSup ((dagger18_bdd hb).mono (atlas18_subset hb)) h⟩

theorem atlas18_bounds (hb : 0 < b) :
    1 ≤ atlas18Base b ∧ atlas18Base b ≤ dagger18Size b ∧ dagger18Size b ≤ atlas18K b := by
  have hg := atlas18_greatest hb
  refine ⟨hg.2 (Or.inl rfl),(dagger18_max hb).2 (atlas18_subset hb hg.1),?_⟩
  rcases (dagger18_max hb).1 with h|⟨n,hn,p,h,hp,he,hr⟩
  · exact h.trans_le (le_max_left _ _)
  letI : NeZero n := hn
  exact hr.symm.trans_le ((atlas18_support hb hp he).trans (le_max_right _ _))

end Selection
