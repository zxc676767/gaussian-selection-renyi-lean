import Sharp10Tune
import Sharp10Chord

/-! Arithmetic endpoint quantities with uniform error allowances.
No integration or differentiation occurs in the sampled expressions. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10Fq (t : ℝ) :=
  (sharp10Aq t*sharp10Cq t - sharp10g*(sharp10Bq t)^2) *
    (1-(t^2/2)*sharp10Kq) + t*(sharp10Kq*(sharp10Aq t*sharp10Bq t))

def sharp10Mq (t : ℝ) := sharp10Cap (sharp10Aq t) (sharp10Bq t) (sharp10Cq t) + 1/10^40

theorem sharp10Fq_error (hy : |y| ≤ 3) : |sharp10Fq y-sharp10F y| ≤ 1/10^15 := by
  obtain ⟨ha,hb,hc⟩ := sharp10_boxes hy
  have hk := sharp10_tilt_box
  have hg : |sharp10g| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [sharp10_g.1,sharp10_g.2]
  have hx : |y^2/2| ≤ 5 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ y^2/2)]
    nlinarith only [(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hh : ZoneQBox 1 1 1 0 := by unfold ZoneQBox; norm_num
  have hA := zoneQ_sub (zoneQ_mul ha hc) (zoneQ_scale hg (zoneQ_sq hb))
  have hB := zoneQ_sub hh (zoneQ_scale hx hk)
  have hC := zoneQ_scale hy (zoneQ_mul hk (zoneQ_mul ha hb))
  have hD := zoneQ_add (zoneQ_mul hA hB) hC
  have he : sharp10F y =
      (sharp9P y*sharp10C y-sharp10g*(sharp10B y)^2)*(1-(y^2/2)*sharp9Kappa) +
        y*(sharp9Kappa*(sharp9P y*sharp10B y)) := by
    unfold sharp10F tiltMargin sharp10g sharp10C sharp10B
    ring
  rw [he]
  exact hD.2.2.trans (by norm_num)

theorem sharp10Mq_cap (hy : |y| ≤ 3) :
    sharp10Cap (sharp9P y) (sharp10B y) (sharp10C y) ≤ sharp10Mq y := by
  obtain ⟨ha,hb,hc⟩ := sharp10_boxes hy
  have hu := zoneQ_scale (show |(4:ℝ)| ≤ 4 by norm_num) ha
  have hv := zoneQ_scale (show |(2:ℝ)| ≤ 2 by norm_num) hb
  have h := zoneQ_add (zoneQ_add (zoneQ_add (zoneQ_add hu hb) (zoneQ_sq hb))
    (zoneQ_mul ha hc)) (zoneQ_mul hv hc)
  have he : |sharp10Cap (sharp10Aq y) (sharp10Bq y) (sharp10Cq y) -
      sharp10Cap (sharp9P y) (sharp10B y) (sharp10C y)| ≤ 1/10^40 :=
    h.2.2.trans (by norm_num)
  unfold sharp10Mq
  linarith only [(abs_le.mp he).1]

def Sharp10Edge (a b : ℝ) : Prop :=
  -3 ≤ a ∧ a ≤ b ∧ b ≤ 3 ∧
    sharp10Mq b * (b-a)^2/8 + 1/10^15 ≤ sharp10Fq a ∧
    sharp10Mq b * (b-a)^2/8 + 1/10^15 ≤ sharp10Fq b

theorem sharp10_edge {a b : ℝ} (h : Sharp10Edge a b) : ∀ t ∈ Icc a b, 0 ≤ sharp10F t := by
  obtain ⟨ha,hab,hb,hl,hr⟩ := h
  have h1 := sharp10Fq_error (abs_le.mpr ⟨ha,hab.trans hb⟩)
  have h2 : |b| ≤ 3 := abs_le.mpr ⟨ha.trans hab,hb⟩
  exact sharp10_cell ha hab hb (sharp10Mq_cap h2)
    (by linarith only [hl,(abs_le.mp h1).2])
    (by linarith only [hr,(abs_le.mp (sharp10Fq_error h2)).2])

end Selection
