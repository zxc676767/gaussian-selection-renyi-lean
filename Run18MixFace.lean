import Run18MixFubini
import Run18BinarySupport
import Run18BinaryCompare

/-! Independence of active-face maxima and the centered order on
each face, including singleton supports. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} [NeZero n] {p q a c : Fin n → ℝ} {r s : Fin n → Fin n}

def mix18Top (r : Fin n → Fin n) (a : Fin n → ℝ) : (Fin n → ℝ) → ℝ :=
  bin18Face (fun i x => x i) r a

def mix18Mean (r : Fin n → Fin n) (a : Fin n → ℝ) :=
  ∫ x, mix18Top r a x ∂gaussianSpace n

def mix18X (r : Fin n → Fin n) (a x : Fin n → ℝ) :=
  mix18Top r a x - mix18Mean r a

theorem mix18_meas (r : Fin n → Fin n) (a : Fin n → ℝ) : Measurable (mix18X r a) := by
  have hh : Measurable (mix18Top r a) :=
    (measurable_offsetTop (fun i => a (r i))).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (r i))
  exact hh.sub measurable_const

theorem mix18_top_int (r : Fin n → Fin n) (a : Fin n → ℝ) :
    Integrable (mix18Top r a) (gaussianSpace n) := faceB_int (canonical_scores n).1 r a

theorem mix18_center (r : Fin n → Fin n) (a : Fin n → ℝ) :
    Integrable (mix18X r a) (gaussianSpace n) ∧
      (∫ x, mix18X r a x ∂gaussianSpace n) = 0 := by
  have h := mix18_top_int r a
  refine ⟨h.sub (integrable_const _),?_⟩
  unfold mix18X
  rw [integral_sub h (integrable_const _),integral_const]
  simp [mix18Mean]

theorem mix18_order (hp : Law p) (hr : Active p r) (a : Fin n → ℝ) :
    mix18Order (gaussianSpace n) (mix18X r a) := by
  letI : Nonempty ↥(positiveSupport p) := (Finset.card_pos.mp (support_pos hp)).to_subtype
  intro t
  rw [bin18_stop_value]
  exact (bin18_compare (mix18_top_int r a) (fun i : ↥(positiveSupport p) => -a i)
    (bin18_face_dist (fun i => measurable_pi_apply i) (canonical_indep n)
      (canonical_map n) hr a) t).1

theorem mix18_disjoint (hr : Active p r) (hs : Active q s)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (a c : Fin n → ℝ) :
    IndepFun (mix18X r a) (mix18X s c) (gaussianSpace n) := by
  have hi := (canonical_indep n).indepFun_finset _ _ hd (fun i => measurable_pi_apply i)
  have hm {v : Fin n → ℝ} {u : Fin n → Fin n} (hu : Active v u) (d : Fin n → ℝ) :
      Measurable (fun x : ↥(positiveSupport v) → ℝ =>
        topValue (fun i => x ⟨u i,mem_positiveSupport.mpr (hu.1 i)⟩ + d (u i)) -
          mix18Mean u d) :=
    ((measurable_offsetTop (fun i => d (u i))).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply
        (⟨u i,mem_positiveSupport.mpr (hu.1 i)⟩ : ↥(positiveSupport v)))).sub measurable_const
  exact hi.comp (hm hr a) (hm hs c)

theorem mix18_price (hp : Law p) (hr : Active p r) :
    ∃ a, gaussianWidth p = mix18Mean r a - ∑ i, p i * a i :=
  bin18_optimal hp hr (fun i => measurable_pi_apply i) (canonical_indep n) (canonical_map n)

end Selection
