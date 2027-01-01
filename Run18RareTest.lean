import Run18RareBox

noncomputable section
open Real
namespace Selection

def rare18C (b D u : ℝ) :=
  (√u+√(D+rare18Error b)+2*b/√D)/floor18A (D+u)

variable {n : ℕ} [NeZero n] {b h c D u : ℝ} {p : Fin n → ℝ} {i : Fin n}

theorem rare18_c_pos (hb : 0 < b) (hd : 0 < D) (hu : 0 ≤ u) :
    0 < rare18C b D u := by
  have h := floor18_a_pos (add_pos_of_pos_of_nonneg hd hu)
  unfold rare18C
  positivity

theorem Rare18Box.test (s : Rare18Box b h p i c) (hD : rare18T b h = D) (hd : 0 < D)
    (hu : D+rare18Error b ≤ floor18U (n-1) b) :
    √b*gaussianWidth p ≤ rare18C b D (floor18U (n-1) b)*rare18Q b h := by
  have hb := s.pars.order.1
  have hn := s.size
  obtain ⟨ht,hl,hr,he,_⟩ := s.band
  rw [hD] at hl hr
  have hs := rare18_upper s.atom.law hn ht (rare18_le hb (hr.trans hu))
  have hh := mul_le_mul_of_nonneg_left hs (sqrt_nonneg b)
  rw [mul_left_comm (√b) (1-p i),rare18_shift hb ht] at hh
  let u := floor18U (n-1) b
  have hp : 0 < u := ((hd.trans_le hl).trans_le hr).trans_le hu
  have ha := floor18_a_pos (add_pos hd hp)
  have hk := rare18_c_pos hb hd hp.le
  have hm := floor18_a_mono.monotone (add_le_add_right hl u)
  have hs' := (mul_le_mul_of_nonneg_left hm ht.1.le).trans he
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs' hk.le))
  rw [mul_left_comm (rare18C b D u),rare18C,div_mul_cancel₀ _ ha.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left (sqrt_le_sqrt hr) _)
    (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr hd) (sqrt_le_sqrt hl))) ht.1.le

end Selection
