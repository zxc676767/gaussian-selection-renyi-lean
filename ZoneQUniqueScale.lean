import ZoneQUniqueSlope
import ZoneQUniqueDiag

/-! Integer sufficient conditions for a rational weight bracket. -/
noncomputable section
open Set
namespace Selection

def zoneQWeightLo (a b : ℤ) (d : ℕ) : ℤ :=
  ((d:ℤ)^2 - max (a^2) (b^2)) *
    min ((zoneQSlopeLo a b d)^2) ((zoneQSlopeHi a b d)^2)

def zoneQWeightHi (a b : ℤ) (d : ℕ) : ℤ :=
  ((d:ℤ)^2 - min (a^2) (b^2)) *
    max ((zoneQSlopeLo a b d)^2) ((zoneQSlopeHi a b d)^2)

def zoneQWeightNum (d p : ℕ) : ℤ :=
  2 * ((2:ℤ)^64 * (64:ℕ).factorial)^2 * (d:ℤ)^130 * (p:ℤ)

abbrev ZoneQWeightCheck (a b c : ℤ) (d p : ℕ) : Prop :=
  0 ≤ a*b ∧ max (a^2) (b^2) ≤ (d:ℤ)^2 ∧ 0 ≤ zoneQSlopeLo a b d * zoneQSlopeHi a b d ∧
    0 ≤ c ∧ c * zoneQWeightHi a b d ≤ zoneQWeightNum d p ∧
      zoneQWeightNum d p ≤ (c+1) * zoneQWeightLo a b d

theorem zoneQ_square_bound {a b x : ℝ} (h : x ∈ Icc a b) (hs : 0 ≤ a*b) :
    x^2 ∈ Icc (min (a^2) (b^2)) (max (a^2) (b^2)) := by
  rcases le_or_gt 0 a with ha|ha
  · exact ⟨(min_le_left _ _).trans (pow_le_pow_left₀ ha h.1 2),
      (pow_le_pow_left₀ (ha.trans h.1) h.2 2).trans (le_max_right _ _)⟩
  have hb : b ≤ 0 := le_of_not_gt fun ht => not_lt_of_ge hs (mul_neg_of_neg_of_pos ha ht)
  exact ⟨(min_le_right _ _).trans (by nlinarith only [h.2,hb]),
    le_trans (by nlinarith only [h.1,h.2,hb] : x^2 ≤ a^2) (le_max_left _ _)⟩

theorem zoneQ_weight_scale {t : ℝ} {a b c : ℤ} {d p : ℕ} (hd : 0 < d)
    (ht : t ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d)) (hh : ZoneQWeightCheck a b c d p) :
    ((d:ℝ)^2 - ((d:ℝ)*t)^2) * ((d:ℝ)^64 * zoneQRodDiag 64 t)^2 ∈
      Icc (zoneQWeightLo a b d : ℝ) (zoneQWeightHi a b d : ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hx : (d:ℝ)*t ∈ Icc (a:ℝ) (b:ℝ) := by
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hd').mp ht.1,(le_div_iff₀ hd').mp ht.2⟩
  obtain ⟨hab,hb,hs,_⟩ := hh
  have hx' := zoneQ_square_bound hx (by exact_mod_cast hab)
  have hy' := zoneQ_square_bound (zoneQSlope_bound hd ht) (by exact_mod_cast hs)
  have hl : max ((a:ℝ)^2) ((b:ℝ)^2) ≤ (d:ℝ)^2 := by exact_mod_cast hb
  unfold zoneQWeightLo zoneQWeightHi
  push_cast
  constructor
  · exact mul_le_mul (sub_le_sub_left hx'.2 _) hy'.1
      (le_min (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (hx'.2.trans hl))
  exact mul_le_mul (sub_le_sub_left hx'.1 _) hy'.2 (sq_nonneg _)
    (sub_nonneg.mpr ((hx'.1.trans hx'.2).trans hl))

theorem zoneQ_weight_scalar {w D L U c d R : ℝ}
    (hw : 0 ≤ w) (hd : 0 < d) (hc : 0 ≤ c) (hD : D ∈ Icc L U)
    (he : w*d*D = R) (hR : 0 < R) (h1 : c*U ≤ R) (h2 : R ≤ (c+1)*L) :
    w ∈ Icc (c/d) ((c+1)/d) := by
  have hp : 0 < D := pos_of_mul_pos_right (hR.trans_eq he.symm) (mul_nonneg hw hd.le)
  constructor
  · apply (div_le_iff₀ hd).mpr
    apply le_of_mul_le_mul_right _ hp
    rw [he]
    exact (mul_le_mul_of_nonneg_left hD.2 hc).trans h1
  apply (le_div_iff₀ hd).mpr
  apply le_of_mul_le_mul_right _ hp
  rw [he]
  exact h2.trans (mul_le_mul_of_nonneg_left hD.1 (add_nonneg hc zero_le_one))

theorem zoneQ_weight_check {x : Fin 64 → ℝ} (hx : StrictMono x) (ho : ZoneRule x)
    (i : Fin 64) {a b c : ℤ} {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (ht : x i ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d)) (hh : ZoneQWeightCheck a b c d p) :
    zoneQWeight (-1) 1 x i ∈ Icc ((c:ℝ)/p) (((c:ℝ)+1)/p) := by
  have hs := zoneQ_weight_scale hd ht hh
  obtain ⟨_,_,_,hc,h1,h2⟩ := hh
  apply zoneQ_weight_scalar (R := (zoneQWeightNum d p:ℝ))
    ((zoneQ_gauss ho).1 i)
      (by exact_mod_cast hp) (by exact_mod_cast hc) hs
  · unfold zoneQWeightNum
    push_cast
    have he := zoneQ_diag_identity hx ho i
    rw [show (2:ℝ)^64 = 18446744073709551616 by norm_num] at he
    rw [← he]
    ring
  · unfold zoneQWeightNum
    push_cast
    have h : (0:ℝ) < (64:ℕ).factorial := by exact_mod_cast Nat.factorial_pos _
    positivity
  · exact_mod_cast h1
  exact_mod_cast h2

end Selection
