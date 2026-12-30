import MinPricing

/-! Uniqueness of the Gaussian supporting price modulo constants on
the positive face. No Hessian or inverse mapping result is needed. -/
noncomputable section
open MeasureTheory Filter Set
namespace Selection

variable {n : ℕ} [NeZero n] {p c d : Fin n → ℝ} {r : Fin n → Fin n} {i j : Fin n}
  {α h : ℝ}

theorem gaussian_min_pricing (hp : Law p) (ha : 1 < α) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ (v : Fin n → ℝ) (T η : ℝ), 0 < T ∧
      (∃ i, 0 < p i ∧ v i = 0) ∧
      (∀ i, 0 < p i → v i ≤ 0 ∧ v i = η + T * p i ^ (α-1)) ∧
      pickMass (gaussianSpace n) (rule p (fun i x => x i) v) = p := by
  subst h
  obtain ⟨r, hr⟩ := active_exists hp
  obtain ⟨v, η, T, hT, htop, _, hmass, hprice⟩ := gaussian_min_normalized ha hp hr hm
  exact ⟨v, T, η, hT, htop, hprice, hmass⟩

theorem same_rule_gap_le (hr : Active p r) (hi : 0 < p i) (hj : 0 < p j)
    (he : rule p (fun k (x : Fin n → ℝ) => x k) c =ᵐ[gaussianSpace n] rule p (fun k (x : Fin n → ℝ) => x k) d) :
    c i - d i ≤ c j - d j := by
  by_contra! h
  have hij : i ≠ j := fun e => by subst j; exact lt_irrefl _ h
  let t := min 1 (c i - d i - (c j - d j))
  have ht : 0 < t := lt_min zero_lt_one (sub_pos.mpr h)
  have hle : 0 + t ≤ 1 := by rw [zero_add]; exact min_le_left _ _
  have ht' : t ≤ c i - d i - (c j - d j) := min_le_right _ _
  obtain ⟨C, hC, hbound⟩ := strip_probability c hij
  have hpos : 0 < (gaussianSpace n (stripBox c i j 0 t)).toReal :=
    lt_of_lt_of_le (by positivity) (hbound 0 t le_rfl ht hle)
  have hn : ∀ᵐ x ∂gaussianSpace n, x ∉ stripBox c i j 0 t := by
    filter_upwards [he, rule_wins (canonical_scores n).2.2 hr d] with x he' hw
    intro hx
    have hm := he'.symm.trans (strip_winner hi hij (le_refl (0 : ℝ)) hx).1
    rw [hm] at hw
    have hlt : x j + d j < x i + d i := hw.2 j hj hij.symm
    have hlo := (strip_bounds hx j).1
    simp only [stripLo, if_neg hij.symm, if_pos rfl, if_true] at hlo
    linarith [(strip_i hx).2]
  have hz : gaussianSpace n (stripBox c i j 0 t) = 0 := by
    simpa only [not_not, Set.setOf_mem_eq] using ae_iff.mp hn
  simp [hz] at hpos


theorem gaussian_price_unique (hp : Law p)
    (hc : pickMass (gaussianSpace n) (rule p (fun i x => x i) c) = p)
    (hd : pickMass (gaussianSpace n) (rule p (fun i x => x i) d) = p) :
    ∃ a : ℝ, ∀ i, 0 < p i → c i = d i + a := by
  obtain ⟨r, hr⟩ := active_exists hp
  let Z := fun (i : Fin n) (x : Fin n → ℝ) => x i
  have hm : ∀ i, Measurable (Z i) := fun i => measurable_pi_apply i
  obtain ⟨hi, hz, ht⟩ := canonical_scores n
  have heq (u : Fin n → ℝ) (hu : pickMass (gaussianSpace n) (rule p Z u) = p) :
      reward (gaussianSpace n) Z (rule p Z u) = gaussianWidth p := by
    have he := (reward_eq_faceCost_iff hi ht hp hr (rule_measurable hm p u) hu u).mpr
      (EventuallyEq.refl _ _)
    exact le_antisymm (reward_le_width hi (rule_measurable hm p u) hu)
      ((width_le_faceCost hi hp hr u).trans_eq he.symm)
  obtain ⟨v, _, _, hu⟩ := prescribed_selection hi hm hz ht hp
  have he := ((hu _ (rule_measurable hm p c) hc).mp (heq c hc)).trans
    ((hu _ (rule_measurable hm p d) hd).mp (heq d hd)).symm
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (support_pos hp)
  have hj' := mem_positiveSupport.mp hj
  refine ⟨c j - d j, ?_⟩
  intro i hi'
  have h1 := same_rule_gap_le hr hi' hj' he
  have h2 := same_rule_gap_le hr hj' hi' he
  linarith

end Selection
