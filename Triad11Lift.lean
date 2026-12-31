import Full10Closed
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def triad11Along (a u z : ℝ) := a + u*(z-a)

theorem triad11_along {a u z l r : ℝ} (ha : a ∈ Icc l r) (hz : z ∈ Icc l r)
    (hu : u ∈ Icc (0:ℝ) 1) : triad11Along a u z ∈ Icc l r := by
  unfold triad11Along
  exact ⟨by linarith only [mul_nonneg hu.1 (sub_nonneg.mpr hz.1),
    mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ha.1)],
    by linarith only [mul_nonneg hu.1 (sub_nonneg.mpr hz.2),
    mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ha.2)]⟩

theorem triad11_interior {a u z l r : ℝ} (ha : a ∈ Icc l r) (hz : z ∈ Ioo l r)
    (hu : u ∈ Ioo (0:ℝ) 1) : triad11Along a u z ∈ Ioo l r := by
  unfold triad11Along
  exact ⟨by linarith only [mul_pos hu.1 (sub_pos.mpr hz.1),
    mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr ha.1)],
    by linarith only [mul_pos hu.1 (sub_pos.mpr hz.2),
    mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr ha.2)]⟩

theorem triad11_path (a z t : ℝ) :
    HasDerivAt (fun u => triad11Along a u z) (z-a) t := by
  simpa [triad11Along] using (((hasDerivAt_id' t).mul_const (z-a)).const_add a)

def triad11Bent (x y L R : ℝ) (f : ℝ → ℝ) (c k : ℝ) : Prop :=
  x*R*f (c+k*y) + y*L*f (c-k*x) ≤ (x+y)*f c

theorem triad11_lift {x y L R c k a : ℝ} {f g : ℝ → ℝ}
    {I : Set ℝ} {F : ℝ → ℝ → ℝ} {scale : ℝ → ℝ}
    (h : triad11Bent x y L R f c k)
    (hc : c ∈ I) (hl : c-k*x ∈ I) (hr : c+k*y ∈ I)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, 0 < scale t)
    (hP : ∀ z ∈ I, F z 0 = 0 ∧ F z 1 = f z ∧ ContinuousOn (F z) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (F z) (scale t * g (triad11Along a t z)) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, triad11Bent x y L R g (triad11Along a t c) (t*k) := by
  obtain ⟨ec,dc,cc,hc'⟩ := hP _ hc
  obtain ⟨el,dl,cl,hl'⟩ := hP _ hl
  obtain ⟨er,dr,cr,hr'⟩ := hP _ hr
  let A := fun t => x*R*F (c+k*y) t + y*L*F (c-k*x) t - (x+y)*F c t
  let B := fun t => x*R*(scale t*g (triad11Along a t (c+k*y))) +
    y*L*(scale t*g (triad11Along a t (c-k*x))) - (x+y)*(scale t*g (triad11Along a t c))
  have hA : ContinuousOn A (Icc 0 1) :=
    ((continuousOn_const.mul cr).add (continuousOn_const.mul cl)).sub (continuousOn_const.mul cc)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope A B zero_lt_one hA fun t ht =>
    (((hr' t ht).const_mul (x*R)).add ((hl' t ht).const_mul (y*L))).sub
      ((hc' t ht).const_mul (x+y))
  refine ⟨t,ht,?_⟩
  have hm : B t ≤ 0 := by
    rw [he]
    simp only [A,ec,el,er,dc,dl,dr,mul_zero,add_zero,sub_zero,div_one]
    exact sub_nonpos.mpr h
  have h1 : triad11Along a t (c+k*y) = triad11Along a t c+t*k*y := by
    unfold triad11Along
    ring
  have h2 : triad11Along a t (c-k*x) = triad11Along a t c-t*k*x := by
    unfold triad11Along
    ring
  unfold B at hm
  rw [h1,h2] at hm
  unfold triad11Bent
  apply le_of_mul_le_mul_left _ (hs t ht)
  linarith only [hm]

end Selection
