import Orbit11Joint
import Orbit11Strip

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {X : Type*} [TopologicalSpace X] {s : Set X}
  {k l m : ℕ} {A E U : X → ℝ}

structure Orbit11Param (s : Set X) (k l m : ℕ) (A E U : X → ℝ) : Prop where
  left : 0 < k
  right : 0 < m
  order : ContinuousOn A s
  entropy : ContinuousOn E s
  angle : ContinuousOn U s
  above : ∀ x ∈ s, 1 < A x
  lo : ∀ x ∈ s, log k < E x
  hi : ∀ x ∈ s, E x < log ((k:ℝ)+l+m)
  unit : ∀ x ∈ s, U x ∈ Ioo (0:ℝ) 1

namespace Orbit11Param
variable (P : Orbit11Param s k l m A E U)
include P

theorem shape (x : X) (hx : x ∈ s) : Orbit11Shape k l m (U x) :=
  ⟨P.left,P.right,(P.unit x hx).1,(P.unit x hx).2⟩

theorem scale (x : X) (hx : x ∈ s) :
    Orbit11Scale k l m (A x) (E x) (U x) (orbit11Radius k l m (A x) (E x) (U x)) :=
  (P.shape x hx).scale (P.above x hx) (P.lo x hx) (P.hi x hx)

variable [FirstCountableTopology X]

theorem radius :
    ContinuousOn (fun x => orbit11Radius k l m (A x) (E x) (U x)) s := by
  have hc : ContinuousOn (fun x => exp ((1 - A x)*E x)) s :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const.sub P.order).mul P.entropy)
  have hF (d : ℝ) (hd : 0 ≤ d) := orbit11_power_joint P.left l m P.angle
    (fun x hx => (P.unit x hx).1.le) P.order P.above hd
  intro x hx
  apply tendsto_order.2
  constructor
  · intro a h₀
    by_cases had : 0 ≤ a
    · have h₁ := (P.shape x hx).power_strict (P.above x hx) (mem_Ici.mpr had)
        (mem_Ici.mpr (P.scale x hx).1.le) h₀
      rw [(P.scale x hx).2] at h₁
      have he := (hF _ had x hx).tendsto.eventually_lt (hc x hx).tendsto h₁
      filter_upwards [self_mem_nhdsWithin,he] with y hy h
      refine ((P.shape y hy).power_strict (P.above y hy)).lt_iff_lt (mem_Ici.mpr had)
        (mem_Ici.mpr (P.scale y hy).1.le) |>.mp ?_
      rw [(P.scale y hy).2]
      exact h
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (lt_of_not_ge had).trans (P.scale y hy).1
  intro b h₀
  have hbd := ((P.scale x hx).1.trans h₀).le
  have h₁ := (P.shape x hx).power_strict (P.above x hx) (mem_Ici.mpr (P.scale x hx).1.le)
    (mem_Ici.mpr hbd) h₀
  rw [(P.scale x hx).2] at h₁
  have he := (hc x hx).tendsto.eventually_lt (hF _ hbd x hx).tendsto h₁
  filter_upwards [self_mem_nhdsWithin,he] with y hy h
  refine ((P.shape y hy).power_strict (P.above y hy)).lt_iff_lt (mem_Ici.mpr (P.scale y hy).1.le)
    (mem_Ici.mpr hbd) |>.mp ?_
  rw [(P.scale y hy).2]
  exact h

theorem law {n : ℕ} (hn : k+l+m ≤ n) :
    ContinuousOn (fun x => orbit11Law (A x) (E x) (U x) hn) s := by
  obtain ⟨h₁,h₂,h₃⟩ := orbit11_scores_joint P.left l m P.angle
    (fun x hx => (P.unit x hx).1.le) P.radius (fun x hx => (P.scale x hx).1.le)
  apply continuousOn_pi.mpr
  intro i
  simp only [orbit11Law,Orbit11Block.ray,Orbit11Block.canon_eval]
  by_cases e : i.val < k
  · simp only [e,if_true]
    exact h₁
  simp only [e,if_false]
  by_cases e' : i.val < k+l
  · simp only [e',if_true]
    exact h₂
  simp only [e',if_false]
  by_cases e'' : i.val < k+l+m
  · simp only [e'',if_true]
    exact h₃
  simp only [e'',if_false]
  exact continuousOn_const

theorem track :
    ContinuousOn (fun x => orbit11Track k l m (A x) (E x) (U x)) s := by
  let hn := le_refl (k+l+m)
  have hk := P.left
  letI : NeZero (k+l+m) := ⟨by omega⟩
  have H (x : X) (hx : x ∈ s) :=
    orbit11_arc_feasible (P.shape x hx) (P.above x hx) (P.lo x hx) (P.hi x hx) hn
  have hc := (gaussianWidth_continuous _).comp (P.law hn) (fun x hx => (H x hx).1)
  apply hc.congr
  intro x hx
  change orbit11Track k l m (A x) (E x) (U x) = _
  rw [orbit11Track,if_neg P.right.ne',orbit11_direct_scale (P.shape x hx) (P.above x hx)
    (P.scale x hx)]
  exact (H x hx).2.2.symm

end Orbit11Param

end Selection
