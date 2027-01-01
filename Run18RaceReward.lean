import Run18RaceEvent
import Run18RarePrice

/-! A lower-tail event for the head and an upper-tail event for its
competitors yield a lower bound on every dual price vector. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} [NeZero n] {i : Fin n} {r : Fin n → Fin n} {v d : ℝ}

theorem Rare18Erase.reward (s : Rare18Erase i r) (hn : 1 < n)
    (a : Fin n → ℝ) (hd : 0 ≤ d)
    (hv : d ≤ gaussianPhi (-v)*(1-(gaussianPhi v)^(n-1))) :
    a i + d*(2*v+value18A i a-a i) ≤
      ∫ x, bin18Max a x ∂gaussianSpace n := by
  let u := 2*v+value18A i a-a i
  let E := race18Event i r a v
  have he : MeasurableSet E := race18_meas i r a v
  have hx := (canonical_scores n).1 i
  have hm : Integrable (fun x => x i+a i) (gaussianSpace n) := hx.add (integrable_const _)
  have hy : Integrable (E.indicator (fun _ => max u 0)) (gaussianSpace n) :=
    (integrable_const _).indicator he
  have hh : (fun x => x i+a i + E.indicator (fun _ => max u 0) x) ≤ bin18Max a := by
    intro x
    change x i+a i + E.indicator (fun _ => max u 0) x ≤ bin18Max a x
    have hu : x i + a i ≤ bin18Max a x := le_topValue (fun k => x k+a k) i
    by_cases h : x ∈ E
    · have hj : x i < -v := h.1
      have ht : v+value18A i a ≤ mix18Top r a x := h.2
      have hl : mix18Top r a x ≤ bin18Max a x := by
        change topValue (fun j => x (r j)+a (r j)) ≤ bin18Max a x
        apply Finset.sup'_le
        exact fun j _ => le_topValue (fun k => x k+a k) (r j)
      rw [indicator_of_mem h]
      rcases le_total u 0 with hu'|hu'
      · rw [max_eq_right hu',add_zero]
        exact hu
      rw [max_eq_left hu']
      unfold u
      linarith only [hj,ht,hl]
    rw [indicator_of_not_mem h,add_zero]
    exact hu
  have hg : Integrable (fun x => x i+a i + E.indicator (fun _ => max u 0) x)
      (gaussianSpace n) := hm.add hy
  have ht := integral_mono hg (bin18_max_int a) hh
  have hE : (∫ x, E.indicator (fun _ => max u 0) x ∂gaussianSpace n) =
      (gaussianSpace n E).toReal * max u 0 := integral_indicator_const _ he
  rw [integral_add hm hy,hE,integral_add hx (integrable_const _),
    gaussianMean (canonical_map n i),zero_add] at ht
  have hk : (∫ _x, a i ∂gaussianSpace n) = a i := by simp
  rw [hk] at ht
  apply le_trans _ ht
  exact add_le_add_left ((mul_le_mul_of_nonneg_left (le_max_left _ _) hd).trans
    (mul_le_mul_of_nonneg_right (hv.trans (s.event hn a v)) (le_max_right _ _))) _

end Selection
