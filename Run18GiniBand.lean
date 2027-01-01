import Run18GiniMass
import Run18GiniScale

/-! A width comparison with error proportional to the tail mass.
The distinguished label can have any size if there are at least two others. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i : Fin n} {c b : ℝ}

theorem Floor18Atom.gini18_band (s : Floor18Atom p i c) (hn : 1 < n)
    (hc : c ≤ 1/2) (hb : 0 < b) :
    let d := 1-p i
    let u := floor18U (n-1) b
    let y := rare18T b d
    d*(√u+√y-12*√b) ≤ √b*gaussianWidth p ∧
      √b*gaussianWidth p ≤ d*(√u+2*√y+10*√b) := by
  have hi := (s.mass hn).1
  have hd := sub_pos.mpr hi.2
  have hs := sqrt_nonneg b
  have he := (race18_k (by omega : 0 < n-1) hb).2
  dsimp only
  by_cases hp : 1/2 ≤ p i
  · have ht := gini18_small hb hd (by linarith only [hp] : 1-p i ≤ 1/2)
    refine ⟨?_,(s.race18_band hn hp hb).2.trans (mul_le_mul_of_nonneg_left ?_ hd.le)⟩
    · rw [he,rare18_sqrt hb]
      have ha := mul_le_mul_of_nonneg_left (s.rare18_row hn hp) hs
      linarith only [ha,mul_nonneg hd.le hs]
    linarith only [ht,hs,gini18_num (rare18T b (1-p i)) (floor18U (n-1) b)]
  have ht : 2 < n := by
    by_contra ht
    have hk := (s.mass hn).2
    rw [show n-1 = 1 by omega,Nat.cast_one,one_mul] at hk
    exact hp (by linarith only [hk,hc])
  have hh : 1/2 ≤ 1-p i := by linarith only [hp]
  have hl := mul_le_mul_of_nonneg_left (gini18_large hb hh) hd.le
  have hh' := mul_le_mul_of_nonneg_right hh hs
  have hr := abs_le.mp (s.rough ht)
  rw [he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hr.1 hs,hh',hl]
  linarith only [mul_le_mul_of_nonneg_left hr.2 hs,hh',
    mul_nonneg hd.le (sqrt_nonneg (rare18T b (1-p i)))]

end Selection
