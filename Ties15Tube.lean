import Ties15Chart

noncomputable section
open Set
namespace Selection

def tube15 : Set Space15 := {p |
  |p.1.re| < 8 ∧ |p.2.re| < 8 ∧ |(p.1+p.2).re| < 8 ∧ p.1.im^2+p.2.im^2 < 1.15^2}

theorem tube15_open : IsOpen tube15 := by
  have h1 : Continuous (fun p : Space15 => |p.1.re|) := by fun_prop
  have h2 : Continuous (fun p : Space15 => |p.2.re|) := by fun_prop
  have h3 : Continuous (fun p : Space15 => |(p.1+p.2).re|) := by fun_prop
  have h4 : Continuous (fun p : Space15 => p.1.im^2+p.2.im^2) := by fun_prop
  exact (isOpen_lt h1 (continuous_const (y := (8:ℝ)))).inter
    ((isOpen_lt h2 (continuous_const (y := (8:ℝ)))).inter
    ((isOpen_lt h3 (continuous_const (y := (8:ℝ)))).inter
    (isOpen_lt h4 (continuous_const (y := (1.15:ℝ)^2)))))

theorem tube15_swap {x y : ℂ} (h : (x,y) ∈ tube15) : (y,x) ∈ tube15 := by
  exact ⟨h.2.1,h.1,by rw [add_comm]; exact h.2.2.1,by rw [add_comm]; exact h.2.2.2⟩

set_option maxHeartbeats 500000 in
theorem tube15_enter {x y : ℝ} (hx : |x| ≤ 4.25) (hy : |y| ≤ 4.25)
    (hs : |x+y| ≤ 6.5) {z t : ℂ} (hz : ‖z‖ ≤ 41.5) (ht : ‖t‖ ≤ 1/4) :
    (chart12Move x z+t,(y:ℂ)+t) ∈ tube15 := by
  let a := z/48
  have hn : ‖a‖ ≤ 0.87 := by
    rw [show a=z/48 from rfl,norm_div,Complex.norm_ofNat]
    linarith only [hz]
  have am := (Complex.abs_im_le_abs a).trans hn
  have ar := (Complex.abs_re_le_abs a).trans hn
  have tm := (Complex.abs_im_le_abs t).trans ht
  have tr := (Complex.abs_re_le_abs t).trans ht
  change |(((x:ℂ)+a)+t).re| < 8 ∧ |((y:ℂ)+t).re| < 8 ∧
    |(((x:ℂ)+a+t)+((y:ℂ)+t)).re| < 8 ∧
    ((x:ℂ)+a+t).im^2+((y:ℂ)+t).im^2 < 1.15^2
  simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,zero_add]
  have h1 : |a.im+t.im| ≤ 1.12 := (abs_add _ _).trans (by linarith only [am,tm])
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) tm 2
  rw [sq_abs] at h2 h3
  refine ⟨?_,?_,?_,by linarith only [h2,h3]⟩
  all_goals
    rw [abs_lt]
    simp only [abs_le] at hx hy hs ar tr
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hs.1,hs.2,ar.1,ar.2,tr.1,tr.2]

theorem tube15_cover : Cover15 tube15 := by
  have h {x y : ℝ} (hx : x ∈ Icc (-0.25:ℝ) 2.25) (hy : y ∈ Icc (-0.25:ℝ) 4.25) :
      |x| ≤ 4.25 ∧ |y| ≤ 4.25 ∧ |x+y| ≤ 6.5 := by
    simp only [abs_le]
    exact ⟨⟨by linarith only [hx.1],by linarith only [hx.2]⟩,⟨by linarith only [hy.1],hy.2⟩,
      by constructor <;> linarith only [hx.1,hy.1,hx.2,hy.2]⟩
  refine ⟨tube15_open,?_,?_⟩
  · intro x hx y hy z hz t ht
    obtain ⟨l,r,s⟩ := h hx hy
    exact tube15_enter l r s hz ht
  intro x hx y hy z hz t ht
  obtain ⟨l,r,s⟩ := h hx hy
  rw [add_comm] at s
  exact tube15_swap (tube15_enter r l s hz ht)

end Selection
