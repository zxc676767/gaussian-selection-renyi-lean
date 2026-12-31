import Cert8Travel
import Cert8Original

/-! Fixed rational targets for interval testing at every angular node. -/
noncomputable section
open Real Finset
namespace Selection

def cert8Entry (xs : List ℤ) (j : ℕ) : ℤ :=
  ∑ t ∈ range 112, xs.reverse[t]?.getD 0 * (cert8Phase (t*(2*j+1)%1536)).1

def cert8Rational (i : Fin 31) (j : ℕ) : ℝ :=
  (cert8Entry (cert8Long i.val) j:ℝ)/cert8Den/10^40 + 5/10^18

theorem cert8_entry (xs : List ℤ) (j : ℕ) :
    (cert8Entry xs j:ℝ)/cert8Den =
    ∑ t ∈ range 112, cert8At xs t * cert8Trig (t*(2*j+1)) := by
  simp only [cert8Entry,Int.cast_sum,Int.cast_mul,sum_div,cert8At,cert8Trig,mul_div_assoc]

theorem cert8_at {xs : List ℤ} (hw : ∀ x ∈ xs, |x| ≤ 10^42) (t : ℕ) :
    |cert8At xs t| ≤ 10^42 := by
  unfold cert8At
  cases h : xs.reverse[t]? with
  | none => simp
  | some x =>
    have hx : x ∈ xs.reverse := List.mem_of_getElem? h
    have he := hw x (by simpa using hx)
    simp only [Option.getD_some]
    exact_mod_cast he

theorem cert8_rational (i : Fin 31) (j : ℕ) :
    |zoneCosFit 384 (cert8LongFit i) (zoneAngle 384 j) - cert8Rational i j| ≤ 1/10^110 := by
  obtain ⟨hl,hw,_⟩ := cert8_wide i
  have he := cert8_fit (cert8Long i.val) (zoneAngle 384 j) (by omega)
  rw [hl] at he
  rw [cert8_long_eq,cert8Rational,cert8_entry,he,add_sub_add_right_eq_sub,
    ← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10^40),
    div_le_iff₀ (by norm_num),zoneCosFit,← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _t ∈ range 112, (10:ℝ)^42*(1/10^120))
  · apply sum_le_sum
    intro t _
    have h : t*zoneAngle 384 j = (↑(t*(2*j+1):ℕ):ℝ)*cert8Theta0 := by
      unfold zoneAngle cert8Theta0
      push_cast
      ring
    rw [← mul_sub,abs_mul,h]
    exact mul_le_mul (cert8_at hw _) (cert8_trig _) (abs_nonneg _) (by norm_num)
  norm_num

theorem cert8_argument (j : ℕ) :
    |3*cos (zoneAngle 384 j) - 3*cert8Trig (2*j+1)| ≤ 3/10^120 := by
  rw [← mul_sub,abs_mul,
    show zoneAngle 384 j = (↑(2*j+1:ℕ):ℝ)*cert8Theta0 by
      unfold zoneAngle cert8Theta0
      push_cast
      ring]
  exact (mul_le_mul_of_nonneg_left (cert8_trig _) (abs_nonneg _)).trans (by norm_num)

theorem cert8_rational_node (i : Fin 31) (j : Fin 384)
    (h : ∀ y : ℝ, |y-3*cert8Trig (2*j.val+1)| ≤ 3/10^120 →
      |gridFixedValue (zoneJobAt i.castSucc) y-cert8Rational i j.val| ≤ 9/10^36) :
    Cert8TightNode i j := by
  unfold Cert8TightNode gridFixedTable
  apply (abs_sub_le _ (cert8Rational i j.val) _).trans
  rw [abs_sub_comm (cert8Rational i j.val)]
  exact (add_le_add (h _ (cert8_argument j.val)) (cert8_rational i _)).trans (by norm_num)

theorem cert8_rational_row (i : Fin 31)
    (h : ∀ j : Fin 384, ∀ y : ℝ, |y-3*cert8Trig (2*j.val+1)| ≤ 3/10^120 →
      |gridFixedValue (zoneJobAt i.castSucc) y-cert8Rational i j.val| ≤ 9/10^36) :
    ZoneRow i.castSucc := cert8_row i fun j => cert8_rational_node i j (h j)

end Selection
