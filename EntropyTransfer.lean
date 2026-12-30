import PowerGain
import EntropyFloor

/-! Inserting mass into a zero coordinate while staying within the entropy budget. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ} {i j k : Fin n} {α u v : ℝ}

theorem transfer_power_change (p : Fin n → ℝ) (hij : i ≠ j) (u α : ℝ) :
    (∑ l, (massTransfer p j i u l) ^ α) = (∑ l, p l ^ α) +
      ((p j + u)^α - p j^α) + ((p i - u)^α - p i^α) := by
  have h (l : Fin n) : (massTransfer p j i u l)^α =
      p l^α + (if l = j then (p j+u)^α - p j^α else 0) +
        (if l = i then (p i-u)^α - p i^α else 0) := by
    by_cases hl : l = j
    · subst l
      simp [massTransfer, Ne.symm hij]
    by_cases hi : l = i
    · subst l
      simp [massTransfer, hij]
    simp [massTransfer, hl, hi]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

theorem insertion_law (hp : Law p) (hij : i ≠ j) (hik : i ≠ k)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v < p i) :
    Law (massTransfer (massTransfer p j i u) k i v) := by
  have hp' := massTransfer_law hp (Ne.symm hij) (t := u)
    ⟨(neg_nonpos.mpr (hp.1 j)).trans_lt hu, by linarith⟩
  refine massTransfer_law hp' (Ne.symm hik) ⟨(neg_nonpos.mpr (hp'.1 k)).trans_lt hv, ?_⟩
  simpa [massTransfer, hij] using (lt_sub_iff_add_lt'.mpr hs)

theorem insertion_entropy (hp : Law p) (hα : 1 < α) (hij : i ≠ j)
    (hi : 0 < p i) (hj : 0 < p j) (hk : p k = 0)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v < p i)
    (hg : p i ^ α + p j ^ α ≤ (p i-u-v)^α + (p j+u)^α) :
    Law (massTransfer (massTransfer p j i u) k i v) ∧
    entropy α (massTransfer (massTransfer p j i u) k i v) ≤ entropy α p := by
  have hik : i ≠ k := fun h => hi.ne' ((congrArg p h).trans hk)
  have hjk : j ≠ k := fun h => hj.ne' ((congrArg p h).trans hk)
  refine ⟨insertion_law hp hij hik hu hv hs, ?_⟩
  apply div_le_div_of_nonpos_of_le (sub_nonpos.mpr hα.le)
  apply Real.log_le_log (power_sum_pos hp α)
  rw [transfer_power_change _ hik, transfer_power_change _ hij]
  have h₁ : massTransfer p j i u k = 0 := by
    simp [massTransfer, Ne.symm hik, Ne.symm hjk, hk]
  have h₂ : massTransfer p j i u i = p i-u := by simp [massTransfer, hij]
  rw [h₁, h₂, Real.zero_rpow (by linarith : α ≠ 0), zero_add]
  linarith [Real.rpow_nonneg hv.le α]


theorem budget_parameters {a b ℓ K : ℝ} (hα : 1 < α) (ha : 0 < a)
    (hab : a ≤ b) (hℓ : 0 ≤ ℓ) (he : a = b → ℓ = 0) (hK : 0 < K) :
    ∃ L : ℝ, ∀ B : ℝ, 0 < B → ∃ N : ℕ, ∃ v : ℝ,
      let t := 1 / ((N:ℝ)+1)
      let u := K*t
      0 < v ∧ 2*v ≤ B ∧ u+v < a ∧ a ^ α + b ^ α ≤ (a-u-v)^α + (b+u)^α ∧
        0 < u * (-(ℓ+t)) + v * L := by
  obtain ⟨E, hE, hg⟩ := power_compensation hα ha hab hℓ he hK
  refine ⟨2/E, fun B hB => ?_⟩
  let t := fun N : ℕ => 1 / ((N:ℝ)+1)
  have ht (N : ℕ) : 0 < t N := by unfold t; positivity
  have hl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hl, Eventually.of_forall ht⟩
  have hb : Tendsto (fun N => 2*(E*(K*t N)*(ℓ+t N))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((((hl.const_mul K).const_mul E).mul (hl.const_add ℓ)).const_mul 2)
  obtain ⟨N, ⟨hs,hp⟩, hN⟩ := ((hr.eventually hg).and (hb.eventually (gt_mem_nhds hB))).exists
  have hu := mul_pos hK (ht N)
  have hv := add_pos_of_nonneg_of_pos hℓ (ht N)
  refine ⟨N, E*(K*t N)*(ℓ+t N), mul_pos (mul_pos hE hu) hv, le_of_lt hN, hs, hp, ?_⟩
  have hx : K*t N * (-(ℓ+t N)) + E*(K*t N)*(ℓ+t N)*(2/E) = K*t N*(ℓ+t N) := by
    field_simp
    ring
  exact (mul_pos hu hv).trans_eq hx.symm

end Selection
