import Orbit12Continuity
import Orbit12Transport

/-! Explicit order-increment quadrature for every support cut.
The upper integration bound 7/17 comes from the proved strong regime.
A larger upper limit gives exactly the same answer. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

variable {n k : ℕ} [NeZero n] [NeZero k] {w α B : ℝ}

def orbit12Quadrature (n k : ℕ) [NeZero n] [NeZero k] (w B : ℝ) :=
  ∫ t, {t : ℝ | t ∈ Ioo 0 B ∧
    orbit12Inverse false k (1+t) w < orbit12Inverse false n (1+t) w}.indicator
      (fun _ => (1:ℝ)) t

theorem orbit12_quadrature (hn : k ≤ n) (hw : w ∈ Icc 0 (orbit11UniformWidth k))
    (hB : 7/17 ≤ B) :
    orbit12Quadrature n k w B = orbit12Cut n k w - 1 := by
  have hh := orbit12_cut_bounds (NeZero.pos k) hn hw.2
  have hC : orbit12Cut n k w - 1 ≤ B := by linarith only [hh.2,hB]
  have hS : {t : ℝ | t ∈ Ioo 0 B ∧
      orbit12Inverse false k (1+t) w < orbit12Inverse false n (1+t) w} =
      Ioo 0 (orbit12Cut n k w - 1) := by
    ext t
    constructor
    · rintro ⟨ht,he⟩
      have h := (orbit12_low_strict (lt_add_of_pos_right _ ht.1) hn hw).mp he
      exact ⟨ht.1,by linarith only [h]⟩
    intro ht
    exact ⟨⟨ht.1,ht.2.trans_le hC⟩,(orbit12_low_strict (lt_add_of_pos_right _ ht.1)
      hn hw).mpr (by linarith only [ht.2])⟩
  rw [orbit12Quadrature,hS,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (volume (Ioo 0 (orbit12Cut n k w-1))).toReal * 1 = _
  rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (sub_nonneg.mpr hh.1),mul_one]

theorem orbit12_both (hn : k ≤ n) (hw : w ∈ Icc 0 (orbit11UniformWidth k))
    (ha : 1 < α) :
    (Orbit12Side true n k α w ∧ Orbit12Side false n k α w) ↔
      α - 1 = orbit12Quadrature n k w (7/17) := by
  rw [orbit12_quadrature hn hw le_rfl,orbit12_cut_big (NeZero.pos k) hn hw ha,
    orbit12_cut_small (NeZero.pos k) hn hw ha]
  constructor
  · rintro ⟨h1,h2⟩
    linarith only [h1,h2]
  intro h
  constructor <;> linarith only [h]

theorem orbit12_all_large (hn : k ≤ n) (hw : w ∈ Icc 0 (orbit11UniformWidth k))
    (ha : 1 < α) :
    Orbit12Above n α w k ↔ α - 1 < orbit12Quadrature n k w (7/17) := by
  have hl : α - 1 < orbit12Cut n k w - 1 ↔ α < orbit12Cut n k w := by constructor <;> intro h <;> linarith only [h]
  rw [orbit12_quadrature hn hw le_rfl,hl,← not_le,
    ←orbit12_cut_small (NeZero.pos k) hn hw ha]
  simp [Orbit12Above,Orbit12Side]

theorem orbit12_all_small (hn : k ≤ n) (hw : w ∈ Icc 0 (orbit11UniformWidth k))
    (ha : 1 < α) :
    (∀ p : Fin n → ℝ, Orbit12Winner false α w p → (positiveSupport p).card ≤ k) ↔
      orbit12Quadrature n k w (7/17) < α - 1 := by
  have hl : orbit12Cut n k w - 1 < α - 1 ↔ orbit12Cut n k w < α := by constructor <;> intro h <;> linarith only [h]
  rw [orbit12_quadrature hn hw le_rfl,hl,← not_le,
    ←orbit12_cut_big (NeZero.pos k) hn hw ha]
  simp [Orbit12Side]

end Selection
