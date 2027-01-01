import Grow18Tail
import Grow18Price
import Grow18Move

/-! Comparison between a face and a face with one extra coordinate. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

variable {n : ℕ} [NeZero n] {r R : Fin n → Fin n} {p c : Fin n → ℝ}
  {i j k : Fin n} {v d s t T u M : ℝ}

theorem Grow18Face.surplus (H : Grow18Face p i j k) (hr : Active p r)
    (hR : Active (grow18Q p i j k d s) R) (c : Fin n → ℝ)
    (hv : 0 < v) (hT : v*T = u) :
    grow18B R (grow18Shift c j k T) ≤ grow18B r c +
      exp (-u)*(∫ x, grow18Error j k v x ∂gaussianSpace n) := by
  have hi := (canonical_scores n).1
  have hg := grow18_error_integrable j k v
  unfold grow18B faceB Selection.surplus
  rw [←integral_mul_left,←integral_add (faceB_int hi r c) (hg.const_mul _)]
  apply integral_mono (faceB_int hi R (grow18Shift c j k T))
    ((faceB_int hi r c).add (hg.const_mul _))
  intro x
  have hle (l) (hl : 0 < p l) :
      x l + c l ≤ topValue (fun a => x (r a) + c (r a)) := by
    have h := le_topValue (fun a => x (r a) + c (r a)) l
    rw [hr.2 l hl] at h
    exact h
  apply topValue_le
  intro a
  change x (R a) + grow18Shift c j k T (R a) ≤
    topValue (fun b => x (r b) + c (r b)) + exp (-u)*grow18Error j k v x
  by_cases ha : R a = k
  · rw [ha,grow18Shift,if_pos rfl]
    linarith only [hle j H.pj,grow18_error_point j k hv hT x]
  rw [grow18Shift,if_neg ha]
  exact le_add_of_le_of_nonneg (hle _ (H.active _ (hR.1 a) ha))
    (mul_nonneg (exp_pos _).le (grow18_error_nonneg j k hv x))

theorem Grow18Face.width (H : Grow18Face p i j k) (hr : Active p r)
    (hq : Law (grow18Q p i j k d (exp (-u))))
    (hc : gaussianWidth p = gaussianFaceCost r p c)
    (hb : grow18B r (bump c i t) ≤ grow18B r c + t*p i + M*t^2)
    (hv : 0 < v) (hT : v*T = u) :
    gaussianWidth (grow18Q p i j k d (exp (-u))) - gaussianWidth p ≤
      exp (-u)*((∫ x, grow18Error j k v x ∂gaussianSpace n) + T) -
      (d*(c i-c j+t) - M*t^2) := by
  obtain ⟨r',hr'⟩ := active_exists hq
  have hh := width_le_faceCost (canonical_scores n).1 hq hr' (grow18Shift (bump c i t) j k T)
  have ha := H.surplus hr hr' (bump c i t) hv hT
  rw [hc]
  unfold gaussianWidth gaussianFaceCost cost
  rw [cost,H.price] at hh
  unfold grow18B at hb ha
  linarith only [hh,ha,hb]

end Selection
