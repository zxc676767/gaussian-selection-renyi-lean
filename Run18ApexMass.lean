import Run18RareHead
import Run18DaggerLabels

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

theorem apex18_mass (hb : 0 < b) (hh' : h < log 2) (hp : Law p) (hv : entropy (1+b) p = h)
    (ht : (positiveMasses p).card ≤ 2) (he : ¬smallEnd p) :
    ∃ i j k : Fin n, 0 < p k ∧ p k = p j ∧ p j < p i ∧ j ≠ k ∧
      p j ≤ h * p i := by
  obtain ⟨a,j,k,hk,hkj,hja,hne,_⟩ := dagger18_labels hp ht he
  obtain ⟨l,hl⟩ := rare18_large hp hb hv
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hh := hl.trans (hi l (Finset.mem_univ _))
  have hji := hja.trans_le (hi a (Finset.mem_univ _))
  have hn : i ≠ j := fun h => hji.ne (congrArg p h.symm)
  have hn' : i ≠ k := fun h => hji.ne (hkj.symm.trans (congrArg p h.symm))
  have h₀ : i ∉ ({j,k} : Finset (Fin n)) := by simp [hn,hn']
  have hc : p i + (p j + p k) ≤ 1 := by
    have hd := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j,k} : Finset (Fin n))) (f := p) (fun x _ _ => hp.1 x)
    simpa only [Finset.sum_insert h₀,Finset.sum_pair hne,hp.2] using hd
  have h₁ : 1/2 < p i := by
    apply lt_of_lt_of_le _ hh
    rw [exp_neg,one_div,inv_lt_inv₀ (by norm_num) (exp_pos _)]
    exact (lt_log_iff_exp_lt (by norm_num)).mp hh'
  have hd : 2*p j ≤ h := by linarith only [hc,hkj,hh,add_one_le_exp (-h)]
  exact ⟨i,j,k,hk,hkj,hji,hne,by
    linarith only [hd,mul_le_mul_of_nonneg_left h₁.le
      ((show 0 ≤ 2*p j by have := hk.trans_eq hkj;positivity).trans hd)]⟩

end Selection
