import Power10Box

noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 15000000
set_option maxRecDepth 4000

theorem power10_chart_01 (s t r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    power10Verify (1.5*s) (1+s) (0.3+0.6*t) (1+t) (1.06*r) (1+r) := by
  dsimp only [power10Verify]
  constructor
  · ring_nf
    positivity
  · ring_nf
    positivity

theorem power10_chart_02 (s t r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    power10Verify (1.5*s) (1+s) (0.6+1.01*t) (1+t) (1.06*r) (1+r) := by
  dsimp only [power10Verify]
  constructor
  · ring_nf
    positivity
  · ring_nf
    positivity

theorem power10_chart_10 (s t r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    power10Verify (1.5+s) 1 (0.3*t) (1+t) (1.06*r) (1+r) := by
  dsimp only [power10Verify]
  constructor
  · ring_nf
    positivity
  · ring_nf
    positivity

theorem power10_chart_11 (s t r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    power10Verify (1.5+s) 1 (0.3+0.6*t) (1+t) (1.06*r) (1+r) := by
  dsimp only [power10Verify]
  constructor
  · ring_nf
    positivity
  · ring_nf
    positivity

theorem power10_chart_12 (s t r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    power10Verify (1.5+s) 1 (0.6+1.01*t) (1+t) (1.06*r) (1+r) := by
  dsimp only [power10Verify]
  constructor
  · ring_nf
    positivity
  · ring_nf
    positivity

theorem power10_coord {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    ∃ t : ℝ, 0 ≤ t ∧ x*(1+t) = a+b*t := by
  refine ⟨(x-a)/(b-x),div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le),?_⟩
  have h : 0 < b-x := sub_pos.mpr hb
  field_simp
  ring

theorem power10_cover {x d y : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1.05) :
    ∃ X D Y : ℝ, 0 < X ∧ 0 < D ∧ 0 < Y ∧ power10Verify (x*X) X (d*D) D (y*Y) Y := by
  obtain ⟨r,hr,hr'⟩ := power10_coord hy (show y < 1.06 by linarith only [hv])
  rw [zero_add] at hr'
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℝ, 0 ≤ t ∧
      (d*(1+t) = 0.3*t ∨ d*(1+t) = 0.3+0.6*t ∨ d*(1+t) = 0.6+1.01*t) := by
    rcases lt_or_ge d 0.3 with h|h
    · obtain ⟨t,ht,e⟩ := power10_coord hd h
      exact ⟨t,ht,Or.inl (by simpa only [zero_add] using e)⟩
    rcases lt_or_ge d 0.6 with he|he
    · obtain ⟨t,ht,e⟩ := power10_coord h he
      exact ⟨t,ht,Or.inr (Or.inl e)⟩
    obtain ⟨t,ht,e⟩ := power10_coord he (show d < 1.01 by linarith only [hu])
    exact ⟨t,ht,Or.inr (Or.inr e)⟩
  rcases lt_or_ge x 1.5 with h|h
  · obtain ⟨s,hs,e⟩ := power10_coord hx h
    refine ⟨1+s,1+t,1+r,by positivity,by positivity,by positivity,?_⟩
    rw [e,zero_add,hr']
    rcases ht' with a|a|a <;> rw [a]
    · exact power10_chart_00 s t r hs ht hr
    · exact power10_chart_01 s t r hs ht hr
    exact power10_chart_02 s t r hs ht hr
  let s := x-1.5
  have hs : 0 ≤ s := sub_nonneg.mpr h
  refine ⟨1,1+t,1+r,zero_lt_one,by positivity,by positivity,?_⟩
  rw [show x*1 = 1.5+s by dsimp only [s];ring,hr']
  rcases ht' with a|a|a <;> rw [a]
  · exact power10_chart_10 s t r hs ht hr
  · exact power10_chart_11 s t r hs ht hr
  exact power10_chart_12 s t r hs ht hr

end Selection
