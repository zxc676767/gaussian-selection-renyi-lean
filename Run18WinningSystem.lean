import Run18WinningModel
import Orbit11Audit
import Orbit11Recover

/-! A direct link from optimal laws to the three-gap equations.
The scale t is chosen canonically from the two extreme groups. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


structure Winning18Data (j m : ℕ) (b a y z d x t : ℝ) : Prop where
  gap : 0 < d
  farther : d < x
  scale : 0 < t
  head : a = winning18J j m d x 0
  middle : y = winning18J j m d x (-d)
  shifted : y = winning18B j m d x
  last : z = winning18V j m d x
  firstPrice : d = t*(a^b-y^b)
  lastPrice : x = t*(a^b-z^b)

variable {n j m : ℕ} [NeZero n] {p : Fin n → ℝ} {s h a y z : ℝ}

theorem winning18_system (hs : 1 < s) (ho : Orbit11Opt true s h p)
    (hl : Orbit11Levels p j 1 m a y z) :
    ∃ d x t, Winning18Data j m (s-1) a y z d x t := by
  obtain ⟨v,hv,_⟩ := ho.stationary hs
  obtain ⟨x,hx,hr,_⟩ := hl.offset_ray hs hv
  let r := orbit11Fraction 1 s a y z
  have hh := hl.fraction hs
  have he := hl.recover_middle (by decide) hr
  have hz := sub_pos.mpr (Real.rpow_lt_rpow hl.pos.le (hl.low.trans hl.top) (sub_pos.mpr hs))
  let t := x/(a^(s-1)-z^(s-1))
  have ht : t*(a^(s-1)-z^(s-1)) = x := div_mul_cancel₀ _ hz.ne'
  refine ⟨r*x,x,t,mul_pos hh.middle hx,mul_lt_of_lt_one_left hx hh.bound,
    div_pos hx hz,?_,?_,?_,?_,?_,ht.symm⟩
  · exact (hl.recover_first hr).symm.trans (winning18_translate j m r x 0)
  · exact he.symm.trans (winning18_translate j m r x (-(r*x)))
  · exact he.symm.trans (winning18_middle j m r x)
  · exact (hl.recover_last hr).symm.trans (winning18_last j hl.right r x)
  rw [← hl.fraction_mul hs one_ne_zero,mul_left_comm t,ht]

end Selection
