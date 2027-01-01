import Ties15Plane

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Selection

abbrev Form15 := Space15 →L[ℂ] ℂ
def Div15 (L : Form15) (v : Space15) (f : Space15 → ℂ) (p : Space15) :=
  if L p = 0 then deriv (fun z : ℂ => f (line15 p v z)) 0 else f p/L p

variable {U : Set Space15} {p v : Space15} {f : Space15 → ℂ} {L : Form15}

theorem line15_map (L : Form15) (p v : Space15) (z : ℂ) :
    L (line15 p v z) = L p + z * L v := by
  simp only [line15,map_add,map_smul,smul_eq_mul]

def Along15 (U : Set Space15) (v : Space15) (f : Space15 → ℂ) :=
  ∀ q : Space15, DifferentiableOn ℂ (fun z => f (line15 q v z)) (line15 q v ⁻¹' U)

theorem along15_center (hd : ∀ p ∈ U, DifferentiableAt ℂ (fun z => f (line15 p v z)) 0) :
    Along15 U v f := by
  intro q z hz
  have h := hd (line15 q v z) hz
  have h0 : DifferentiableAt ℂ (fun w => f (line15 (line15 q v z) v w)) (z-z) := by
    rwa [sub_self]
  have hh : DifferentiableAt ℂ (fun y => f (line15 (line15 q v z) v (y-z))) z :=
    h0.comp (f := fun y => y-z) z ((differentiableAt_id' (𝕜 := ℂ) (x := z)).sub_const z)
  simpa only [line15_slide,show ∀ y : ℂ, z+(y-z)=y by intro y; abel] using hh.differentiableWithinAt
    (s := line15 q v ⁻¹' U)

theorem div15_off (h : L p ≠ 0) : Div15 L v f p = f p/L p :=
  if_neg h

theorem div15_eq (h : L p = 0 → f p = 0) : L p * Div15 L v f p = f p := by
  by_cases hl : L p = 0
  · rw [hl,zero_mul,h hl]
  · rw [div15_off hl,mul_div_cancel₀ _ hl]

theorem div15_off_cont (hc : ContinuousAt f p) (hl : L p ≠ 0) :
    ContinuousAt (Div15 L v f) p := by
  refine (hc.div L.continuous.continuousAt hl).congr ?_
  filter_upwards [L.continuous.continuousAt.eventually_ne hl] with q hq
  exact (div15_off hq).symm

theorem div15_along (ho : IsOpen U) (hl : L v = 1) (hd : Along15 U v f)
    (ht : ∀ p ∈ U, L p = 0 → f p = 0) : Along15 U v (Div15 L v f) := by
  apply along15_center
  intro p hp
  let R := line15 p v ⁻¹' U
  have hr : R ∈ 𝓝 (0:ℂ) :=
    (line15_pre ho p v).mem_nhds (by simpa only [mem_preimage,line15_zero] using hp)
  by_cases h : L p = 0
  · have he : (fun z => Div15 L v f (line15 p v z)) =
        dslope (fun z => f (line15 p v z)) 0 := by
      funext z
      by_cases hz : z = 0
      · subst z
        rw [line15_zero,dslope_same,Div15,if_pos h]
      · have he : L (line15 p v z) = z := by rw [line15_map,h,hl,mul_one,zero_add]
        rw [div15_off (he.symm ▸ hz : L (line15 p v z) ≠ 0),dslope_of_ne _ hz,
          slope_def_field,line15_zero,ht p hp h,sub_zero,sub_zero,he]
    rw [he]
    exact ((Complex.differentiableOn_dslope hr).mpr (hd p)).differentiableAt hr
  have hn : L (line15 p v 0) ≠ 0 := by rwa [line15_zero]
  have ha : DifferentiableAt ℂ (fun z => L (line15 p v z)) 0 := by
    simp_rw [line15_map]
    fun_prop
  refine (((hd p).differentiableAt hr).div ha hn).congr_of_eventuallyEq ?_
  filter_upwards [ha.continuousAt.eventually_ne hn] with z hz
  exact div15_off hz

theorem div15_cont (ho : IsOpen U) (hl : L v = 1) (hd : Along15 U v f)
    (hf : ContinuousOn f U) (ht : ∀ p ∈ U, L p = 0 → f p = 0) :
    ContinuousOn (Div15 L v f) U := by
  intro p hp
  by_cases h : L p = 0
  · apply ContinuousAt.continuousWithinAt
    apply line15_restore ho hp (div15_along ho hl hd ht)
    intro z hz hz'
    exact div15_off_cont (hf.continuousAt (ho.mem_nhds hz'))
      (by rwa [line15_map,h,hl,mul_one,zero_add])
  exact (div15_off_cont (hf.continuousAt (ho.mem_nhds hp)) h).continuousWithinAt

end Selection
