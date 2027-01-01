import Ties15Symmetry
import Ties15Odd

noncomputable section
open Set Filter
open scoped Topology
namespace Selection

/-- A split at fixed mean. The scalar q is the divided difference of
the two powers and extends to their common price derivative. -/
structure Split15 (A : ℂ → Disk12Data) : Prop where
  u : ∀ i, ContinuousAt (fun z => (A z).u i) 0
  g : ∀ i, ContinuousAt (fun z => (A z).g i) 0
  d : ∀ i, ContinuousAt (fun z => (A z).d i) 0
  reflect : ∀ᶠ z : ℂ in 𝓝 0, A (-z) = (A z).relabeled 1 0 2
  gradient : ∃ q : ℂ → ℂ, ContinuousAt q 0 ∧
    (∀ᶠ z in 𝓝 (0:ℂ), (A z).u 0-(A z).u 1 = z*q z) ∧
    (A 0).g 0*q 0 = (A 0).d 0

def jet15 (x y q : ℂ) (a : Disk12Data) :=
  let B := q*y*(x+y)
  let C := disk12C x y a
  let W := y*(x+y)
  y^2*(a.g 0*(B+C)-W*a.d 0) +
    (-(x+y))^2*(a.g 1*(B-C)-W*a.d 1) +
    x*(a.g 2*(x*B+C*(-(2*y+x)))-x*W*a.d 2)

theorem jet15_eq {x y q : ℂ} {a : Disk12Data} (h : a.u 0-a.u 1 = x*q) :
    disk12HN x y a = x*jet15 x y q a := by
  unfold disk12HN disk12HT disk12B disk12W jet15
  rw [h]
  ring

theorem jet15_zero {y q : ℂ} {a : Disk12Data}
    (hs : a = a.relabeled 1 0 2) (hq : a.g 0*q = a.d 0) : jet15 0 y q a = 0 := by
  have hu : a.u 0 = a.u 1 := congrArg (fun b => b.u 0) hs
  have hg : a.g 0 = a.g 1 := congrArg (fun b => b.g 0) hs
  have hd : a.d 0 = a.d 1 := congrArg (fun b => b.d 0) hs
  unfold jet15 disk12C
  rw [hu,←hg,←hd,←hq]
  ring

set_option maxHeartbeats 900000 in
theorem Split15.deriv_zero {A : ℂ → Disk12Data} (h : Split15 A) (b : ℂ) :
    deriv (fun z => disk12HN z (b-z/2) (A z)) 0 = 0 := by
  obtain ⟨q,hq,he,hd⟩ := h.gradient
  let J := fun z => jet15 z (b-z/2) (q z) (A z)
  have hu := h.u
  have hg := h.g
  have hd' := h.d
  have hc : ContinuousAt J 0 := by
    have X := continuousAt_id' (0:ℂ)
    have Y : ContinuousAt (fun z => b-z/2) (0:ℂ) :=
      continuousAt_const.sub (X.div_const _)
    have Z := X.add Y
    have W := Y.mul Z
    have B := (hq.mul Y).mul Z
    have C := ((Y.mul (hu 0)).sub (Z.mul (hu 1))).add (X.mul (hu 2))
    have T : ContinuousAt (fun z => -(2*(b-z/2)+z)) (0:ℂ) :=
      ((continuousAt_const.mul Y).add X).neg
    exact (((Y.pow 2).mul (((hg 0).mul (B.add C)).sub (W.mul (hd' 0)))).add
      ((Z.neg.pow 2).mul (((hg 1).mul (B.sub C)).sub (W.mul (hd' 1))))).add
      (X.mul (((hg 2).mul ((X.mul B).add (C.mul T))).sub ((X.mul W).mul (hd' 2))))
  have h0 : J 0 = 0 := jet15_zero (by simpa only [neg_zero] using h.reflect.self_of_nhds) hd
  have hf : ∀ᶠ z in 𝓝 (0:ℂ), disk12HN z (b-z/2) (A z) = z*J z :=
    he.mono fun _ hz => jet15_eq hz
  apply HasDerivAt.deriv
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim := (hc.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)).tendsto
  rw [h0] at hlim
  refine hlim.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hf,self_mem_nhdsWithin] with z hz hz'
  rw [slope_def_field,hz,hf.self_of_nhds,zero_mul,sub_zero,sub_zero,
    mul_div_cancel_left₀ _ (show z ≠ 0 from hz')]

theorem Split15.odd {A : ℂ → Disk12Data} (h : Split15 A) (b : ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ), disk12HN (-z) (b-(-z)/2) (A (-z)) = -disk12HN z (b-z/2) (A z) := by
  filter_upwards [h.reflect] with z hz
  rw [hz,show b-(-z)/2 = b-z/2+z by ring,ties15_swap]

end Selection
