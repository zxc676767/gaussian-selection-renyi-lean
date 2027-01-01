import Run18RaceReward
import Run18RaceUnion
import Run18RareUpper
import Orbit12Mix

/-! A finite two-sided estimate in the complementary regime. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i : Fin n} {c : ℝ}

theorem Floor18Atom.race18_small (s : Floor18Atom p i c) (hn : 1 < n)
    (hu : (↑(n-1 : ℕ):ℝ)*(1-p i) ≤ 1) :
    let t := √(log (↑(n-1 : ℕ):ℝ)-log (1-p i))
    (1-p i)*(2*t-8) ≤ gaussianWidth p ∧
      gaussianWidth p ≤ (1-p i)*(2*t+1/t) := by
  have hb := (s.mass hn).1
  have hd : 1-p i ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_lt_self _ hb.1⟩
  let t := √(log (↑(n-1 : ℕ):ℝ)-log (1-p i))
  refine ⟨?_,rare18_pair_bound s.law hn hd⟩
  change (1-p i)*(2*t-8) ≤ _
  rcases le_total t 4 with hl|hl
  · exact (mul_nonpos_of_nonneg_of_nonpos hd.1.le (by linarith only [hl])).trans
      (orbit12_nonneg s.law)
  have hv := race18_probability (show 0 < n-1 by omega) hd.1 hu hl
  obtain ⟨r,hr⟩ := rare18_erase hn i
  obtain ⟨a,ha⟩ := mix18_price s.law (show Active p id from ⟨s.pos,fun _ _ => rfl⟩)
  rw [ha,s.charge hn a]
  change _ ≤ (∫ x, bin18Max a x ∂gaussianSpace n) - _
  have hm := hr.reward (v := t-4) hn a hd.1.le hv
  linarith only [hm]

end Selection
