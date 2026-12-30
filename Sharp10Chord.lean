import Sharp10Cap
import Mathlib.Analysis.Convex.Jensen

/-! A second derivative majorant and two endpoint checks certify
the entire interval. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

variable {a b M : ℝ}

theorem sharp10_chord (hab : a ≤ b) (hp : 0 ≤ M)
    (hV : ∀ t ∈ Icc a b, sharp10V t ≤ M)
    (ha : M*(b-a)^2/8 ≤ sharp10F a) (hb : M*(b-a)^2/8 ≤ sharp10F b) :
    ∀ t ∈ Icc a b, 0 ≤ sharp10F t := by
  let c := (a+b)/2
  let G := fun t => sharp10F t - M/2*(t-c)^2
  let D := fun t => sharp10U t - M*(t-c)
  have h1 (t : ℝ) : HasDerivAt G (D t) t := by
    convert (sharp10F_deriv t).sub ((((hasDerivAt_id' t).sub_const c).pow 2).const_mul (M/2)) using 1
    unfold D
    norm_num
    ring
  have h2 (t : ℝ) : HasDerivAt (deriv G) (sharp10V t - M) t := by
    rw [show deriv G = D from funext fun x => (h1 x).deriv]
    convert (sharp10U_deriv t).sub (((hasDerivAt_id' t).sub_const c).const_mul M) using 1
    ring
  have hm : ConcaveOn ℝ (Icc a b) G := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
      (fun t _ => (h1 t).differentiableAt.differentiableWithinAt)
      (fun t _ => (h2 t).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv (deriv G) t ≤ 0
    rw [(h2 t).deriv]
    exact sub_nonpos.mpr (hV t ht)
  have hl : 0 ≤ G a := by unfold G c; linarith only [ha]
  have hr : 0 ≤ G b := by unfold G c; linarith only [hb]
  intro t ht
  have hz := hm.min_le_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) ht
  exact ((le_min hl hr).trans hz).trans
    (sub_le_self _ (mul_nonneg (show 0 ≤ M/2 by linarith only [hp]) (sq_nonneg _)))

theorem sharp10_cell (ha : -3 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hm : sharp10Cap (sharp9P b) (sharp10B b) (sharp10C b) ≤ M)
    (hl : M*(b-a)^2/8 ≤ sharp10F a) (hr : M*(b-a)^2/8 ≤ sharp10F b) :
    ∀ t ∈ Icc a b, 0 ≤ sharp10F t := by
  have hp : 0 ≤ M := by
    have h1 := sharp10P_pos b
    have h2 := sharp10B_pos b
    have h3 := sharp10C_pos b
    apply le_trans _ hm
    unfold sharp10Cap
    positivity
  refine sharp10_chord hab hp ?_ hl hr
  intro t ht
  exact (sharp10V_cap (abs_le.mpr ⟨ha.trans ht.1,ht.2.trans hb⟩) ht.2).trans hm

end Selection
