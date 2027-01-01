import Run18FloorAtom
import GaussianCandidates
import Rank8Split

/-! The dual optimal offset gap is bounded by the width divided by
the mass left over after removing the leading atom. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} [NeZero n] {a h c : ℝ} {p v : Fin n → ℝ} {i j : Fin n}

theorem PriceSolution.floor18_cost (hs : PriceSolution a h p v)
    (hf : ∀ j, 0 < p j) :
    gaussianWidth p = (∫ x, bin18Max v x ∂gaussianSpace n) - ∑ j, p j*v j := by
  have hr : Active p id := ⟨hf,fun _ _ => rfl⟩
  obtain ⟨hz,_,ht⟩ := canonical_scores n
  have hm := rule_measurable (Z := fun i (x : Fin n → ℝ) => x i)
    (fun i => measurable_pi_apply i) p v
  rw [←hs.value]
  exact (reward_eq_faceCost_iff hz ht hs.law hr hm hs.realized v).mpr
    (Filter.EventuallyEq.refl _ _)

theorem floor18_price_bound (v : Fin n → ℝ) (i : Fin n) :
    v i ≤ (∫ x, bin18Max v x ∂gaussianSpace n) := by
  have hi := (canonical_scores n).1 i
  have he : (∫ x, x i ∂gaussianSpace n) = 0 := gaussianMean (canonical_map n i)
  have hle : (fun x => x i + v i) ≤ bin18Max v :=
    fun x => le_topValue (fun j => x j + v j) i
  have h := integral_mono (hi.add (integrable_const _)) (bin18_max_int v) hle
  simpa only [Pi.add_apply,integral_add hi (integrable_const _),he,integral_const,
    measure_univ,ENNReal.one_toReal,one_smul,zero_add] using h

theorem PriceSolution.floor18_gap (hs : PriceSolution a h p v) (ha : 1 < a)
    (ht : Floor18Atom p i c) (hn : 1 < n) (hj : j ≠ i) :
    (1-p i)*(v i-v j) ≤ gaussianWidth p := by
  have he (k : Fin n) (hk : k ≠ i) : v k = v j := by
    have hm := (ht.flat k hk).trans (ht.flat j hj).symm
    exact le_antisymm (hs.rank_le ha (ht.pos k) hm.le) (hs.rank_le ha (ht.pos j) hm.ge)
  have hav : value18A i v = v j := by
    have hu : (∑ k ∈ Finset.univ.erase i, v k) = ∑ _k ∈ Finset.univ.erase i, v j :=
      Finset.sum_congr rfl fun k hk => he k (Finset.mem_erase.mp hk).1
    rw [value18A,hu,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (by omega))]
  rw [hs.floor18_cost ht.pos,ht.charge hn,hav]
  linarith only [floor18_price_bound v i]

end Selection
