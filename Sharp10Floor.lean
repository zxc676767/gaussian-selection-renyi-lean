import Sharp10Error

/-! Quantitative slack on all verified cells. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


variable {a b M : ℝ}

theorem sharp10_chord_floor (hab : a ≤ b) (hp : 0 ≤ M)
    (hV : ∀ t ∈ Icc a b, sharp10V t ≤ M)
    (ha : M*(b-a)^2/8 + z ≤ sharp10F a) (hb : M*(b-a)^2/8 + z ≤ sharp10F b) :
    ∀ t ∈ Icc a b, z ≤ sharp10F t := by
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
  have hl : z ≤ G a := by unfold G c; linarith only [ha]
  have hr : z ≤ G b := by unfold G c; linarith only [hb]
  intro t ht
  have hz := hm.min_le_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) ht
  exact ((le_min hl hr).trans hz).trans
    (sub_le_self _ (mul_nonneg (show 0 ≤ M/2 by linarith only [hp]) (sq_nonneg _)))

theorem sharp10Fq_fine (hy : |y| ≤ 3) : |sharp10Fq y-sharp10F y| ≤ 1/10^16 := by
  obtain ⟨ha,hb,hc⟩ := sharp10_boxes hy
  have hk := sharp10_tilt_box
  have hg : |sharp10g| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [sharp10_g.1,sharp10_g.2]
  have hx : |y^2/2| ≤ 5 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ y^2/2)]
    nlinarith only [(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hh : ZoneQBox 1 1 1 0 := by unfold ZoneQBox; norm_num
  have hA := zoneQ_sub (zoneQ_mul ha hc) (zoneQ_scale hg (zoneQ_sq hb))
  have hB := zoneQ_sub hh (zoneQ_scale hx hk)
  have hC := zoneQ_scale hy (zoneQ_mul hk (zoneQ_mul ha hb))
  have hD := zoneQ_add (zoneQ_mul hA hB) hC
  have he : sharp10F y =
      (sharp9P y*sharp10C y-sharp10g*(sharp10B y)^2)*(1-(y^2/2)*sharp9Kappa) +
        y*(sharp9Kappa*(sharp9P y*sharp10B y)) := by
    unfold sharp10F tiltMargin sharp10g sharp10C sharp10B
    ring
  rw [he]
  exact hD.2.2.trans (by norm_num)

theorem sharp10_edge_floor (h : Sharp10Edge a b) :
    ∀ t ∈ Icc a b, 9/10^16 ≤ sharp10F t := by
  obtain ⟨ha,hab,hb,hl,hr⟩ := h
  have h2 : |b| ≤ 3 := abs_le.mpr ⟨ha.trans hab,hb⟩
  have hm := sharp10Mq_cap h2
  have hp : 0 ≤ sharp10Mq b := by
    have h1 := sharp10P_pos b
    have h2 := sharp10B_pos b
    have h3 := sharp10C_pos b
    apply le_trans _ hm
    unfold sharp10Cap
    positivity
  refine sharp10_chord_floor hab hp ?_ ?_ ?_
  · intro t ht
    exact (sharp10V_cap (abs_le.mpr ⟨ha.trans ht.1,ht.2.trans hb⟩) ht.2).trans hm
  · linarith only [hl,(abs_le.mp (sharp10Fq_fine (abs_le.mpr ⟨ha,hab.trans hb⟩))).2]
  linarith only [hr,(abs_le.mp (sharp10Fq_fine h2)).2]

end Selection
