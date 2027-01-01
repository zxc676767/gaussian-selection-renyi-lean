import Run18RaceSmall
import Run18RaceParts
import Run18RareRow

noncomputable section
open Real Set
namespace Selection

theorem Floor18Atom.race18_band {n : ℕ} [NeZero n] {b c : ℝ} {p : Fin n → ℝ} {i : Fin n}
    (s : Floor18Atom p i c) (hn : 1 < n) (hh : 1/2 ≤ p i) (hb : 0 < b) :
    let d := 1-p i
    let y := rare18T b d
    let u := floor18U (n-1) b
    d*(race18W y u - 8*√b) ≤ √b*gaussianWidth p ∧
      √b*gaussianWidth p ≤ d*(race18W y u + 2*b/√y) := by
  have hm : 0 < n-1 := by omega
  have hx := (s.mass hn).1
  have hd : 1-p i ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have he : 2*b/√(rare18T b (1-p i)) = √b*(2/rare18L (1-p i)) := by
    have h₀ := rare18_shift hb hd (n-1)
    rw [(race18_k hm hb).2,rare18_sqrt hb] at h₀
    rw [rare18_sqrt hb]
    linarith only [h₀]
  dsimp only
  rw [he]
  rcases le_total ((↑(n-1 : ℕ):ℝ)*(1-p i)) 1 with hl|hl
  · let t := √(log (↑(n-1 : ℕ):ℝ)-log (1-p i))
    obtain ⟨ht,hr,hv⟩ := race18_small_branch hm hb hd hl
    obtain ⟨ha,hc⟩ := s.race18_small hn hl
    have hw : 1/t ≤ 2/rare18L (1-p i) := by
      rw [div_le_div_iff₀ ht (rare18_scale hd).1,one_mul]
      exact hr
    have hf := hc.trans (mul_le_mul_of_nonneg_left (add_le_add_left hw _) hd.1.le)
    unfold t at hf
    rw [hv]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ha (sqrt_nonneg b)],
      by linarith only [mul_le_mul_of_nonneg_left hf (sqrt_nonneg b)]⟩
  obtain ⟨ht,hr⟩ := race18_large_branch hm hb hd.1 hl
  have ha := s.rare18_row hn hh
  have hc := rare18_upper s.law hn hd ht
  rw [hr]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left ha (sqrt_nonneg b)],
    by linarith only [mul_le_mul_of_nonneg_left hc (sqrt_nonneg b)]⟩

end Selection
