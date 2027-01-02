import Run18OrderQuadInner

/-! For a continuous nonnegative function the quadrature computes the minimum clipped at one. No continuity beyond the rectangle is assumed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable {p : ℝ × ℝ} {F : ℝ × ℝ → ℝ}
open scoped Classical

def orderquad18T (F : ℝ × ℝ → ℝ) (x y a c : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, if orderquad18I F x y a c t = 0 then (1:ℝ) else 0

theorem orderquad18_threshold (hxy : x < y) (hac : a < c)
    (hf : ContinuousOn F (orderquad18D x y a c))
    (hn : ∀ p ∈ orderquad18D x y a c, 0 ≤ F p) :
    orderquad18T F x y a c = min 1 (sInf (F '' orderquad18D x y a c)) := by
  let m := sInf (F '' orderquad18D x y a c)
  have hm : 0 ≤ m := by
    apply le_csInf
    · exact Set.Nonempty.image F ⟨(x,a),left_mem_Icc.mpr hxy.le,left_mem_Icc.mpr hac.le⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hn p hp
  have hu : Ioc (0:ℝ) 1 ∩ Iic m = Ioc 0 (min 1 m) := by
    ext t
    simp only [mem_inter_iff,mem_Ioc,mem_Iic,le_min_iff,and_assoc]
  have he : orderquad18T F x y a c =
      ∫ t in Ioc (0:ℝ) 1, (Iic m).indicator (fun _ => (1:ℝ)) t := by
    unfold orderquad18T
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    simp only [indicator,mem_Iic,orderquad18_inner hxy hac hf,m]
  rw [he,setIntegral_indicator measurableSet_Iic,hu,setIntegral_const,Real.volume_Ioc,
    sub_zero,ENNReal.toReal_ofReal (le_min zero_le_one hm),smul_eq_mul,mul_one]

theorem orderquad18_zero (hxy : x < y) (hac : a < c)
    (hf : ContinuousOn F (orderquad18D x y a c))
    (hn : ∀ p ∈ orderquad18D x y a c, 0 ≤ F p) :
    orderquad18T F x y a c = 0 ↔ sInf (F '' orderquad18D x y a c) = 0 := by
  rw [orderquad18_threshold hxy hac hf hn]
  constructor
  · intro h
    rcases min_choice (1:ℝ) (sInf (F '' orderquad18D x y a c)) with h'|h'
    · exact False.elim (one_ne_zero (h'.symm.trans h))
    exact h'.symm.trans h
  intro h
  rw [h,min_eq_right zero_le_one]

end Selection
