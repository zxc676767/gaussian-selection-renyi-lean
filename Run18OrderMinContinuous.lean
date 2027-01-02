import Run18OrderMinPair

/-! The finite minimum is continuous throughout the closed rectangle, including points with a zero-length integral. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]
variable {p : ℝ × ℝ} {z : ℕ × ℕ}
open scoped Classical

def ordermin18Box (x y a c : ℝ) := Icc x y ×ˢ Icc a c

def ordermin18M (n : ℕ) (E : Set (ℕ × ℕ)) (x y a c : ℝ) :=
  sInf (ordermin18F n E x y '' ordermin18Box x y a c)

theorem ordermin18_cont (ha : 0 < a) (E : Set (ℕ × ℕ)) :
    ContinuousOn (ordermin18F n E x y) (ordermin18Box x y a c) := by
  by_cases he : (ordermin18Pairs n E).Nonempty
  · unfold ordermin18F
    simp only [dif_pos he]
    have hp : Continuous (fun p : ℝ × ℝ => ordersides18P x y p.1) := by
      unfold ordersides18P
      fun_prop
    apply hp.continuousOn.add
    apply ContinuousOn.finset_inf'_apply (f:=ordermin18G n x y) he
    intro z _ p hp
    have hb : 0 < p.2 := ha.trans_le hp.2.1
    exact ((orderarea18_result continuousAt_snd hb (continuousAt_const (y:=x))
      continuousAt_fst z.1).add (orderarea18_result continuousAt_snd hb continuousAt_fst
      (continuousAt_const (y:=y)) z.2)).continuousWithinAt
  unfold ordermin18F
  simp only [dif_neg he]
  exact continuousOn_const

theorem ordermin18_attain (ha : 0 < a) (hc : a ≤ c) (hxy : x ≤ y) (E : Set (ℕ × ℕ)) :
    ∃ p ∈ ordermin18Box x y a c, ordermin18M n E x y a c = ordermin18F n E x y p ∧
      ∀ w ∈ ordermin18Box x y a c, ordermin18F n E x y p ≤ ordermin18F n E x y w := by
  have hk : IsCompact (ordermin18Box x y a c) := isCompact_Icc.prod isCompact_Icc
  exact hk.exists_sInf_image_eq_and_le
    ⟨(x,a),left_mem_Icc.mpr hxy,left_mem_Icc.mpr hc⟩ (ordermin18_cont ha E)

end Selection
