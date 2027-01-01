import Upper17Branch
import Upper17Cross

noncomputable section
open Set Real
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h u d : ℝ}

def upper17P (k l m : ℕ) (α : ℝ) (z : Upper17Plane) :=
  orbit11Power k l m α z.1 z.2

def upper17W (B : Orbit11Block n k l m) (z : Upper17Plane) :=
  gaussianWidth (B.ray z.1 z.2)

def upper17Sol (B : Orbit11Block n k l m) (α h : ℝ) :=
  upper17Curve (upper17P k l m α) (upper17W B)
    (exp ((1-α)*h)) (fill15Upper n α h)

def upper17Core (B : Orbit11Block n k l m) (α h : ℝ) : Set Upper17Plane :=
  {z | z.1 ∈ Ioo (0:ℝ) 1 ∧ z ∈ upper17Sol B α h}

theorem upper17_solution (B : Orbit11Block n k l m) (ha : 1 < α)
    (hh : h ∈ Ioo 0 (log n)) (hk : 0 < k) {z : Upper17Plane} (hz : z ∈ upper17Sol B α h) :
    Orbit11Opt true α h (B.ray z.1 z.2) := by
  have hp := B.ray_law hk z.1 z.2
  have he := (entropy_fiber_eq_power hp ha h).mpr ((B.ray_power ha _ _).trans hz.2.1)
  refine ⟨hp,he,?_⟩
  simp only [if_true]
  refine isMaxOn_iff.mpr fun p hp => ?_
  exact (orbit11_max_bound ha hp.1 hp.2).trans_eq
    ((fill15_upper_value ha hh).symm.trans hz.2.2.symm)

theorem upper17_interior (B : Orbit11Block n k l (n-(k+l)))
    (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (hr : (k,l) ∈ fill15UpperRows n h)
    (hl : 0 < l) (z : Upper17Plane) :
    z ∈ upper17Core B α h ↔ z.1 ∈ upper17Wins n α h (k,l) ∧
      z.2 = orbit11Radius k l (n-(k+l)) α h z.1 := by
  rcases z with ⟨u,d⟩
  constructor
  · rintro ⟨hu,hd,he,hw⟩
    obtain ⟨R,lo,hi⟩ := upper17_shape hh hr hu
    have hd' : orbit11Radius k l (n-(k+l)) α h u = d :=
      R.radius_eq ha ⟨hd,he⟩
    refine ⟨⟨hl,hu,?_⟩,hd'.symm⟩
    change orbit11Track k l (n-(k+l)) α h u = _
    rw [orbit11Track,if_neg R.right.ne',orbit11_direct_eq R ha lo hi,hd',←B.arc_value R hd]
    exact hw
  rintro ⟨⟨_,hu,hw⟩,he⟩
  change d = orbit11Radius k l (n-(k+l)) α h u at he
  subst d
  obtain ⟨R,lo,hi⟩ := upper17_shape hh hr hu
  have hs := R.scale ha lo hi
  refine ⟨hu,hs.1,hs.2,?_⟩
  change orbit11Track k l (n-(k+l)) α h u = _ at hw
  rw [orbit11Track,if_neg R.right.ne',orbit11_direct_eq R ha lo hi,←B.arc_value R hs.1] at hw
  exact hw

theorem upper17_compact (B : Orbit11Block n k l (n-(k+l)))
    (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (hr : (k,l) ∈ fill15UpperRows n h)
    (hl : 0 < l) : IsCompact (closure (upper17Core B α h)) := by
  have hb : upper17Core B α h ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*rankU (α-1)) := by
    intro z hz
    obtain ⟨hu,he⟩ := (upper17_interior B ha hh hr hl z).mp hz
    exact ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2.1.le,he.trans_le (upper17_radius_bound ha hh hr hu)⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal hb (isClosed_Icc.prod isClosed_Icc))

end Selection