import Run18QuotaTail
import Run18QuotaCompare
import FullSupport

/-! All alphabet sizes from two on. The entropy level is prescribed
by the binary law and varies with the Rényi order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a u : ℝ} {p : Fin n → ℝ} {i j : Fin n}

theorem quota18_front (hn : 1 < n) (hij : i ≠ j)
    (hu : u ∈ Ioo (0:ℝ) (1/2)) (ha : 1 < a)
    (hs : (a-1)*(1+log n) ≤ 1/400) (hd : tail18Gap n (a-1) ≤ -log (1-u))
    (hp : Orbit11Opt true a (entropy a (quota18Vec i j u)) p) :
    ∃ k l, k ≠ l ∧ 1-p k ∈ Ioc (0:ℝ) u ∧
      ∀ j, j ≠ k → j ≠ l → p j ≤ tail18Radius (a-1)/(n:ℝ)^2 := by
  have hm : ∃ k l, k ≠ l ∧ (∀ j, p j ≤ p k) ∧
      ∀ j, j ≠ k → j ≠ l → p j ≤ tail18Radius (a-1)/(n:ℝ)^2 := by
    by_cases h : 2 < n
    · exact quota18_tail h hij hu ha hs hd hp
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
    obtain ⟨l,hl⟩ : ∃ l, k ≠ l := by
      by_cases he : k = i
      · exact ⟨j,he.symm ▸ hij⟩
      exact ⟨i,he⟩
    exact ⟨k,l,hl,fun j => hk j (Finset.mem_univ _),fun j hj hj' => by omega⟩
  obtain ⟨k,l,hkl,hk,ht⟩ := hm
  have hh : 0 < entropy a (quota18Vec i j u) := by
    refine lt_of_lt_of_le ?_ (quota18_pair_entropy hij ha hu).1
    exact neg_pos.mpr (log_neg (by linarith only [hu.2]) (by linarith only [hu.1]))
  have hf := gaussian_max_full_support hp.1 ha hh hp.2.1 (by simpa only [if_true] using hp.2.2)
  have hv : positiveSupport p = Finset.univ := by
    ext r
    simp [mem_positiveSupport,hf]
  have hkp := mix18_interval hp.1 (by simpa [hv] using hn) (mem_positiveSupport.mpr (hf k))
  have hku := quota18_head ha hp.1 hu ((quota18_budget hp.1 hij hu ha).mp hp.2.1.le) hk
  exact ⟨k,l,hkl,⟨sub_pos.mpr hkp.2,by linarith only [hku]⟩,ht⟩

end Selection
