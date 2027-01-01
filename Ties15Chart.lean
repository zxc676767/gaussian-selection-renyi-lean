import Ties15Hessian
import Circle12Join

noncomputable section
open Set Metric Complex
namespace Selection

/-- An open domain containing the coordinate disks and their translates.
The definition is independent of the function to be extended. -/
structure Cover15 (U : Set Space15) : Prop where
  live : IsOpen U
  x : ∀ x ∈ Icc (-0.25:ℝ) 2.25, ∀ y ∈ Icc (-0.25:ℝ) 4.25,
    ∀ z : ℂ, ‖z‖ ≤ 41.5 → ∀ t : ℂ, ‖t‖ ≤ 1/4 → (chart12Move x z+t,(y:ℂ)+t) ∈ U
  y : ∀ x ∈ Icc (-0.25:ℝ) 2.25, ∀ y ∈ Icc (-0.25:ℝ) 4.25,
    ∀ z : ℂ, ‖z‖ ≤ 41.5 → ∀ t : ℂ, ‖t‖ ≤ 1/4 → ((x:ℂ)+t,chart12Move y z+t) ∈ U

variable {U : Set Space15} {F : Space15 → ℂ} {a : Space15 → Disk12Data}

theorem Regular15.disk (hf : Regular15 U F) {r : ℝ} (p w : Space15)
    (hu : ∀ z : ℂ, ‖z‖ ≤ r → line15 p w z ∈ U) :
    DiffContOnCl ℂ (fun z => F (line15 p w z)) (ball 0 r) := by
  apply DifferentiableOn.diffContOnCl
  exact (hf.lines w p).mono fun z hz => hu z (by
    simpa only [mem_closedBall,dist_zero_right] using closure_ball_subset_closedBall hz)

set_option maxHeartbeats 800000 in
theorem Regular15.diagonal (hf : Regular15 U F)
    (hb : ∀ p ∈ U, (a p).bounded) (he : ∀ p ∈ U, disk12W p.1 p.2^3*F p = ties15N a p)
    {x y : ℂ} (hu : ∀ t : ℂ, ‖t‖ ≤ 1/4 → (x+t,y+t) ∈ U) :
    Chart12Diagonal (fun x y => F (x,y)) x y := by
  constructor
  · have eq (z : ℂ) : line15 (x,y) (1,1) z = (x+z,y+z) := by
      apply Prod.ext
      · change x+z*1=x+z
        rw [mul_one]
      · change y+z*1=y+z
        rw [mul_one]
    simpa only [eq] using hf.disk (r := 1/4) (x,y) (1,1) (by simpa only [eq] using hu)
  intro z hz
  have h := hu z hz.le
  exact ⟨a (x+z,y+z),hb (x+z,y+z) h,he (x+z,y+z) h⟩

theorem Jets15.chart (hj : Jets15 U a) (hu : Cover15 U) (hf : Regular15 U (ties15N a))
    (hb : ∀ p ∈ U, (a p).bounded) {G : ℝ → ℝ → ℝ}
    (ht : ∀ x ∈ Icc (-0.25:ℝ) 2.25, ∀ y ∈ Icc (-0.25:ℝ) 4.25, x*y*(x+y) ≠ 0 →
      ties15N a (x,y) = disk12W x y ^ 3 * (G x y:ℂ)) :
    ∃ H, Chart12Extends G H := by
  obtain ⟨F,hF,he⟩ := hj.remove hu.live hf
  refine ⟨fun x y => F (x,y),?_⟩
  intro x hx y hy
  have h1 (z : ℂ) (hz : ‖z‖ ≤ 41.5) : (chart12Move x z,(y:ℂ)) ∈ U := by
    simpa only [add_zero] using hu.x x hx y hy z hz 0 (by norm_num)
  have h2 (z : ℂ) (hz : ‖z‖ ≤ 41.5) : ((x:ℂ),chart12Move y z) ∈ U := by
    simpa only [add_zero] using hu.y x hx y hy z hz 0 (by norm_num)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hn
    have h : ((x:ℂ),(y:ℂ)) ∈ U := by simpa [chart12Move] using h1 0 (by norm_num)
    have hne : disk12W x y ≠ 0 := by
      simpa only [disk12W,ofReal_mul,ofReal_add,ofReal_zero] using
        (Complex.ofReal_ne_zero.mpr hn)
    exact mul_left_cancel₀ (pow_ne_zero 3 hne) ((he _ h).trans (ht x hx y hy hn))
  · have e (z : ℂ) : line15 (x,y) (1/48,0) z = (chart12Move x z,(y:ℂ)) := by
      apply Prod.ext
      · change (x:ℂ)+z*(1/48) = (x:ℂ)+z/48
        ring
      · change (y:ℂ)+z*0 = (y:ℂ)
        ring
    simpa only [e] using hF.disk (r := 41.5) (x,y) (1/48,0) (by simpa only [e] using h1)
  · have e (z : ℂ) : line15 (x,y) (0,1/48) z = ((x:ℂ),chart12Move y z) := by
      apply Prod.ext
      · change (x:ℂ)+z*0 = (x:ℂ)
        ring
      · change (y:ℂ)+z*(1/48) = (y:ℂ)+z/48
        ring
    simpa only [e] using hF.disk (r := 41.5) (x,y) (0,1/48) (by simpa only [e] using h2)
  · intro z hz
    exact hF.diagonal hb he (hu.x x hx y hy z (by simpa [mem_sphere] using (mem_sphere.mp hz).le))
  intro z hz
  exact hF.diagonal hb he (hu.y x hx y hy z (by simpa [mem_sphere] using (mem_sphere.mp hz).le))

end Selection
