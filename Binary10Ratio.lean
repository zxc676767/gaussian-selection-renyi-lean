import Full10Main
import PowerProfile

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Finset
variable {n : ℕ} {p : Fin n → ℝ} {α c : ℝ}

def binary10Edge (α c : ℝ) := log (powerProfile 1 α c) / (1-α)

theorem binary10_entropy (ha : 1 < α) (hp : Law p) (i : Fin n)
    (hmax : ∀ l, p l ≤ p i) (hu : p i < c) (hc : 1/2 < c) (hc1 : c ≤ 1) :
    binary10Edge α c < entropy α p := by
  have he (t : ℝ) (ht : 0 ≤ t) : t ^ α = t * t ^ (α-1) := by
    have h := Real.rpow_add_of_nonneg ht (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr ha.le)
    rwa [show 1+(α-1) = α by ring,Real.rpow_one] at h
  have hb (S : Finset (Fin n)) (a : ℝ) (h : ∀ l ∈ S, p l ≤ a) :
      (∑ l ∈ S, p l ^ α) ≤ (∑ l ∈ S, p l) * a ^ (α-1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun l hl => ?_)
    rw [he _ (hp.1 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp.1 _) (h l hl) (sub_nonneg.mpr ha.le))
      (hp.1 _)
  have hprof (a : ℝ) (h1 : 1/2 ≤ a) (h2 : a < c) :
      a^α+(1-a)^α < powerProfile 1 α c := by
    have h := rightProfileStrict (k := 1) (by norm_num) ha
      (a := a) (b := c) (by norm_num; exact ⟨h1,h2.le.trans hc1⟩)
      (by norm_num; exact ⟨hc.le,hc1⟩) h2
    simpa only [powerProfile,Nat.cast_one,div_one,one_mul] using h
  suffices hs : (∑ l, p l ^ α) < powerProfile 1 α c from
    div_lt_div_of_neg_of_lt (sub_neg.mpr ha) (Real.log_lt_log (power_sum_pos hp α) hs)
  rcases le_total (1/2:ℝ) (p i) with hi|hi
  · apply lt_of_le_of_lt _ (hprof (p i) hi hu)
    have hs : (∑ l ∈ univ.erase i, p l) = 1-p i :=
      eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ _)).trans hp.2)
    have hl (l) (hl : l ∈ univ.erase i) : p l ≤ 1-p i :=
      (single_le_sum (f := p) (fun k _ => hp.1 k) hl).trans_eq hs
    have h := hb _ _ hl
    rw [hs,← he _ (sub_nonneg.mpr (law_le_one hp i))] at h
    rw [← add_sum_erase _ _ (mem_univ i)]
    exact add_le_add_left h _
  apply lt_of_le_of_lt _ (hprof _ le_rfl hc)
  have h := hb univ _ (fun l _ => (hmax l).trans hi)
  rw [hp.2,one_mul] at h
  rw [show (1:ℝ)-1/2=1/2 by norm_num,he _ (by norm_num)]
  linarith only [h]

def binary10C : ℝ := exp 2 / (exp 2 + 1)

theorem binary10_limit (ha : 1 < α) (hp : Law p) {i k : Fin n}
    (hk : 0 < p k) (hki : p k < p i) (hmax : ∀ l, p l ≤ p i)
    (hh : log (p i / p k) < 2) :
    binary10Edge α binary10C < entropy α p := by
  have h1 : 1 < exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hd : 0 < exp 2 + 1 := by positivity
  unfold binary10C
  refine binary10_entropy ha hp i hmax ?_ ((lt_div_iff₀ hd).mpr (by linarith only [h1]))
    ((div_le_iff₀ hd).mpr (by linarith))
  have hs : p i + p k ≤ 1 := by
    have hne : i ≠ k := fun h => hki.ne (congrArg p h.symm)
    have h : (∑ l ∈ ({i,k} : Finset (Fin n)), p l) ≤ ∑ l, p l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hp.1 l)
    simpa [hne,hp.2] using h
  have h2 := (div_lt_iff₀ hk).mp
    ((Real.log_lt_iff_lt_exp (div_pos (hk.trans hki) hk)).mp hh)
  exact (lt_div_iff₀ hd).mpr (by linarith only [h2,mul_le_mul_of_nonneg_left hs (exp_pos 2).le])

end Selection
