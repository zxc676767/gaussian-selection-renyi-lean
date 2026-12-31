import Slide11Lines
import GridFixed

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def quarter11Target (ρ m : ℝ) := m * (750000/1000000*m+ρ)


def Quarter11Sign (y ρ u m : ℝ) :=
  let G := momentZoneG (fun _ => 3)
  0 < momentZoneR G u y * (m-u) + momentZoneD G u y * (momentZoneQ u - quarter11Target ρ m)

def Quarter11Dom (y m Q : ℝ) :=
  m^2-1 < Q ∧ ∀ u, 0 ≤ u → momentZoneR (momentZoneG (fun _ => 3)) u y * (m-u) ≤
    momentZoneD (momentZoneG (fun _ => 3)) u y * (Q-momentZoneQ u)

theorem quarter11_get {y ρ u m Q : ℝ} (hu : 0 ≤ u) (hd : Quarter11Dom y m Q)
    (hs : Quarter11Sign y ρ u m) : quarter11Target ρ m < Q := by
  have h := hd.2 _ hu
  simp only [Quarter11Sign] at hs
  apply lt_of_mul_lt_mul_left _ (momentZoneD_pos (momentZoneG_kernel gridRate_three) u y).le
  linarith only [h,hs]

theorem quarter11_down {y ρ m a : ℝ} (hm : 0 < m) (ha : m ≤ a) (h : Quarter11Sign y ρ 0 a) :
    Quarter11Sign y ρ 0 m := by
  have h0 : momentZoneQ 0 = 0 := by simp [momentZoneQ]
  let G := momentZoneG (fun _ => 3)
  let D := momentZoneD G 0 y
  let R := momentZoneR G 0 y
  have hD : 0 < D := momentZoneD_pos (momentZoneG_kernel gridRate_three) _ _
  simp only [Quarter11Sign,quarter11Target,h0,sub_zero] at h ⊢
  have hlin : 0 < R - D*(750000/1000000*a+ρ) := by
    apply pos_of_mul_pos_right _ (hm.trans_le ha).le
    linarith only [h]
  have hlin' : 0 < R - D*(750000/1000000*m+ρ) := by
    linarith only [hlin,mul_nonneg hD.le (sub_nonneg.mpr ha)]
  linarith only [mul_pos hm hlin']

theorem quarter11_between {y ρ m u a b : ℝ} (ha : a ≤ m) (hb : m ≤ b)
    (h1 : Quarter11Sign y ρ u a) (h2 : Quarter11Sign y ρ u b) : Quarter11Sign y ρ u m := by
  rcases ha.eq_or_lt with he|hl
  · rwa [← he]
  simp only [Quarter11Sign,quarter11Target] at h1 h2 ⊢
  apply pos_of_mul_pos_right _ (sub_pos.mpr (hl.trans_le hb)).le
  have hD := momentZoneD_pos (momentZoneG_kernel gridRate_three) u y
  linarith only [mul_pos (sub_pos.mpr hl) h2,mul_nonneg (sub_nonneg.mpr hb) h1.le,
    mul_nonneg (mul_nonneg hD.le (sub_nonneg.mpr (ha.trans hb)))
      (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]

theorem quarter11_after {ρ m Q a : ℝ} (ha : 0 < a) (hm : a ≤ m)
    (hq : m^2-1 < Q) (h : 1 < a * (250000/1000000*a-ρ)) : quarter11Target ρ m < Q := by
  have h1 : 0 < 250000/1000000*a-ρ := pos_of_mul_pos_right (zero_lt_one.trans h) ha.le
  have h2 := mul_le_mul hm (show 250000/1000000*a-ρ ≤ 250000/1000000*m-ρ by linarith)
    h1.le (ha.trans_le hm).le
  unfold quarter11Target
  linarith only [h,h2,hq]

end Selection
