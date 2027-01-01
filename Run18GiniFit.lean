import Run18GiniLevel

/-! Matched estimates at small scaled entropy and small depth. The extra
positive term in the lower bound also controls bounded support sizes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

structure Gini18Fit (b h u z y : ℝ) : Prop where
  ypos : y ∈ Icc 0 (max (rare18T b h) 0+rare18Error b)
  upos : 0 ≤ u
  zpos : 0 ≤ z
  mass : (gini18C/2)*√b ≤ z*(floor18A (y+u)+b)
  lower : √u+√y-12*√b ≤ z*(floor18A (y+u)+b)
  upper : z*floor18A (y+u) ≤ √u+2*√y+10*√b

variable {n : ℕ} [NeZero n] {b h c : ℝ} {p : Fin n → ℝ} {i : Fin n}

theorem Floor18Atom.gini18_fit (s : Floor18Atom p i c) (hn : 1 < n)
    (hc : c ≤ 1/2) (h₀ : Gini18Level b h) (he : entropy (1+b) p = h) :
    Gini18Fit b h (floor18U (n-1) b) (race18Z b h (gaussianWidth p)) (rare18T b (1-p i)) := by
  have hb := h₀.order.1
  have hq := (rare18_charge hb h₀.level).1
  have hi := (s.mass hn).1
  have hd := sub_pos.mpr hi.2
  have hm : 0 < n-1 := by omega
  obtain ⟨h3,h4⟩ := rare18_power hm hb hi (s.power hn (by linarith only [hb]) he)
  obtain ⟨hl,hu⟩ := s.gini18_band hn hc hb
  let z := race18Z b h (gaussianWidth p)
  have hz : 0 ≤ z := div_nonneg
    (mul_nonneg (sqrt_nonneg _) (orbit12_nonneg s.law)) hq.le
  have hmul : z*rare18Q b h = √b*gaussianWidth p := div_mul_cancel₀ _ hq.ne'
  refine ⟨gini18_range h₀ hd (sub_le_self _ hi.1.le) h4,
    mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hm)),hz,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hd
    rw [←mul_assoc,mul_comm _ (√b),mul_left_comm (1-p i) (race18Z b h (gaussianWidth p))]
    exact ((mul_le_mul_of_nonneg_left (s.gini18_mass hn hc) (sqrt_nonneg b)).trans_eq
      hmul.symm).trans (mul_le_mul_of_nonneg_left h4 hz)
  · apply le_of_mul_le_mul_left _ hd
    rw [mul_left_comm (1-p i) (race18Z b h (gaussianWidth p))]
    exact (hl.trans_eq hmul.symm).trans (mul_le_mul_of_nonneg_left h4 hz)
  apply le_of_mul_le_mul_left _ hd
  rw [mul_left_comm (1-p i) (race18Z b h (gaussianWidth p))]
  exact ((mul_le_mul_of_nonneg_left h3 hz).trans_eq hmul).trans hu

end Selection
