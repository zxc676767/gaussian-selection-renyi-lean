import Sharp9Tune
import Sharp9Bounds
import Sharp9Jets
import Sharp9Three

/-! The only singularity of the reduced test can be removed analytically.
The radius and the tilt are independent of the ambient dimension, the
choice of prices and the entropy order above the threshold. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open SharpGap

def sharp9Kappa := sharp9Tune (1-(triadOrder-1)) (3/(4*√π)) (9/(4*π*√3))
  (6*(∫ x, sharp9W x)-(3/(4*√π))/2)

theorem sharp9_D0 : (9/(4*π*√3))/3 = (1-(triadOrder-1))*(3/(4*√π))^2 := by
  linarith only [triad_identity triadOrder]

theorem sharp9_critical :
    0.04 < sharp9Kappa ∧ sharp9Kappa < 0.16 ∧
    ∃ r ∈ Ioc (0:ℝ) (16/5), Sharp9Test sharp9Kappa (triadOrder-1) r := by
  obtain ⟨ha,hb,hc,hg⟩ := sharp9_enclosures
  rw [← sharp9_a0] at ha
  obtain ⟨hl,hu,h1,h2⟩ := sharp9_tuning ha hb hc hg sharp9_bounds sharp9_square sharp9_D0
  have h := nearUniform_law (by decide : 0 < 3)
  have hp : Differentiable ℝ sharp9P := gaussianJ_differentiable h 0
  have hd : Differentiable ℝ (deriv sharp9P) := gaussianJ_twice h 0
  have he : Differentiable ℝ (deriv (deriv sharp9P)) := gaussianJ_thrice h 0
  obtain ⟨r,hr,ht⟩ := sharp9_margin_local (κ := sharp9Kappa) (β := triadOrder-1)
    hp hd he sharp9_P0 sharp9_P4
    (by rw [sharp9_P2,sharp9_P1]; exact sharp9_D0)
    (by rw [sharp9_P3,sharp9_P2,sharp9_P1]; exact h1)
    (by rw [sharp9_P3,sharp9_P2,sharp9_P1]; exact h2)
  have hv : 0.04 < sharp9Kappa := hl
  have hw : sharp9Kappa < 0.16 := hu
  refine ⟨hv,hw,min r (16/5),⟨lt_min hr (by norm_num),min_le_right _ _⟩,
    by linarith only [hv],by linarith only [hw],?_⟩
  intro t htx
  have hm := min_le_left r (16/5)
  exact ht t ⟨by linarith only [htx.1,hm],by linarith only [htx.2,hm,hr]⟩

theorem sharp9_monotone {r : ℝ} (hc : Sharp9Test κ β r) (hr : r ≤ 16/5)
    (ha : β ≤ α) : Sharp9Test κ α r := by
  refine ⟨hc.1,hc.2.1,?_⟩
  intro t ht
  have hw := sharp9_weight hc.1 hc.2.1
    (show t ∈ Icc (-16/5:ℝ) (16/5) from
      ⟨by linarith only [hr,ht.1],by linarith only [hr,ht.2]⟩)
  apply (hc.2.2 t ht).trans
  unfold tiltMargin
  exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) (sq_nonneg _)) _) hw.le) _

theorem sharp9_diagonal :
    ∃ r ∈ Ioc (0:ℝ) (16/5),
    ∀ {m : ℕ} {u w : Fin m → ℝ} {i j l : Fin m} {α : ℝ}, triadOrder ≤ α → Law u →
      (positiveSupport u).card = 3 → 0 < u i → 0 < u j → 0 < u l →
      i ≠ j → i ≠ l → j ≠ l → w l ≤ w j → w j ≤ w i → w l < w i →
      w i-w l ≤ r →
      0 < divided (scorePower u w α) (w i) (w j) - divided (scorePower u w α) (w j) (w l) := by
  obtain ⟨r,hr,hc⟩ := sharp9_critical.2.2
  refine ⟨r,hr,?_⟩
  intro m u w i j l α hα hp hn hi hj hl hij hil hjl h2 h1 h3 hs
  exact sharp9_small (sharp9_monotone hc hr.2 (sub_le_sub_right hα 1)) hr.2
    (by linarith only [triad_interval.1,hα]) hp hn hi hj hl hij hil hjl h1 h2 h3 hs

end Selection
