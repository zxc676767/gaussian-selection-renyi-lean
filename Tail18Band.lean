import Full18Count

/-! Entropy of a two-block law as a threshold for the number of small atoms. -/
noncomputable section
open Real Set
namespace Selection

def tail18Level (j l : ℕ) (a d : ℝ) : ℝ :=
  log (twoPower j l a (1-l*d))/(1-a)

variable {n j l : ℕ} {p : Fin n → ℝ} {a d : ℝ}

theorem tail18_position (hj : 0 < j) (hl : 0 < l)
    (hd : 0 < d) (hsmall : ((j:ℝ)+l)*d < 1) :
    1-(l:ℝ)*d ∈ Ioo ((j:ℝ)/(j+l)) 1 := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  constructor
  · rw [← twoPower_order hj hl,sub_sub_cancel,mul_div_cancel_left₀ _ hl'.ne',
      lt_div_iff₀ hj']
    linarith only [hsmall]
  exact sub_lt_self _ (mul_pos hl' hd)

theorem tail18_match (hj : 0 < j) (hl : 0 < l) (ha : 1 < a)
    (hd : 0 < d) (hsmall : ((j:ℝ)+l)*d < 1) :
    TwoRoot j l a (tail18Level j l a d) (1-(l:ℝ)*d) := by
  have ht := tail18_position hj hl hd hsmall
  have hpos := twoPower_strict hj hl ha
    (left_mem_Icc.mpr (ht.1.trans ht.2).le) (Ioo_subset_Icc_self ht) ht.1
  rw [twoPower_uniform hj hl] at hpos
  refine ⟨ht,?_⟩
  rw [tail18Level,mul_div_cancel₀ _ (sub_neg.mpr ha).ne,
    exp_log ((exp_pos _).trans hpos)]

theorem tail18_range (hj : 0 < j) (hl : 0 < l) (ha : 1 < a)
    (hd : 0 < d) (hsmall : ((j:ℝ)+l)*d < 1) :
    log j < tail18Level j l a d ∧ tail18Level j l a d < log ((j:ℝ)+l) := by
  have he := tail18_match hj hl ha hd hsmall
  exact twoPower_range hj hl ha he.1 he.2

theorem tail18_block (hp : Law p) (ha : 1 < a)
    (s : Finset (Fin n)) (hc : s.card = j) (hj : 0 < j) :
    (j:ℝ)*((∑ i ∈ s, p i)/j)^a ≤ ∑ i ∈ s, (p i)^a := by
  have hpos : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hw : ∑ _i ∈ s, (j:ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,hc,mul_inv_cancel₀ hpos.ne']
  have hd : ∀ i ∈ s, p i ∈ Ici (0:ℝ) := fun i _ => hp.1 i
  have hJ := (strictConvexOn_rpow ha).convexOn.map_sum_le
    (w := fun _ : Fin n => (j:ℝ)⁻¹) (fun _ _ => (inv_pos.mpr hpos).le) hw hd
  simp only [smul_eq_mul,← Finset.mul_sum] at hJ
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hJ hpos.le).trans_eq
    (by rw [← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul])

end Selection

