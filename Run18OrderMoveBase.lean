import Run18TailFlatPattern
import GaussianExtrema

/-! A candidate minimizing at another order cannot lose to a current minimizer of strictly larger entropy at that other order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordmove18_pattern {p : Fin (n+1) → ℝ} (hu : 0 < u)
    (hh : h ∈ Ioo 0 (log 2)) (ho : Orbit11Opt false (1+u) h p) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ TwoPattern p 1 k := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  exact tailflat18_pattern (j:=j) (lt_add_of_pos_right _ hu) hh ho
    (fun i => hj i (Finset.mem_univ i))

theorem ordmove18_compare [NeZero n] (hv : 0 < v)
    (he : entropy (1+u) p = h)
    (hp : Orbit11Opt false (1+v) (entropy (1+v) p) p)
    (hq : Orbit11Opt false (1+u) h q) :
    entropy (1+v) q ≤ entropy (1+v) p := by
  apply le_of_not_gt
  intro ht
  have hh := gaussian_min_strict (lt_add_of_pos_right _ hv) hp.1 hq.1 ht hp.2.2
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy (1+u) r = h} q := hq.2.2
  exact hh.not_le (isMinOn_iff.mp hm p ⟨hp.1,he⟩)

end Selection
