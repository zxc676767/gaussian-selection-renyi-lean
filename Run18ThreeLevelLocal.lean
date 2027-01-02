import Run18ThreeLevelOrder
import Fill15Final

/-! An interior minimizer on a sorted level segment would minimize on its entire face locally. Strict sorting makes the extra inequalities open near it. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem threelevel18_distinct (h₁ : 0 < r 2) (h₂ : r 2 < r 1) (h₃ : r 1 < r 0) :
    3 ≤ (positiveMasses r).card := by
  have hs : ({r 0,r 1,r 2} : Finset ℝ) ⊆ positiveMasses r := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rw [mem_positiveMasses]
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,(h₁.trans h₂).trans h₃,rfl⟩
    · exact ⟨1,h₁.trans h₂,rfl⟩
    exact ⟨2,h₁,rfl⟩
  have hc : ({r 0,r 1,r 2} : Finset ℝ).card = 3 := by
    simp [h₂.ne',h₃.ne',(h₂.trans h₃).ne']
  exact hc.ge.trans (Finset.card_le_card hs)

theorem threelevel18_open (ha : 1 < α) (hp : ThreeLevel18 α h p)
    (hq : ThreeLevel18 α h q) (hr : ThreeLevel18 α h r)
    (hu : p 0 < r 0) (hv : r 0 < q 0) :
    ∃ s : Fin 3 → ℝ, ThreeLevel18 α h s ∧ s 0 ∈ Ioo (p 0) (q 0) ∧
      gaussianWidth s < gaussianWidth r := by
  obtain ⟨h₁,h₂,h₃⟩ := hp.interior hq hr ha hu hv
  by_contra! hn
  have hm : IsLocalMinOn gaussianWidth (full10Face α h r) r := by
    have hc (i : Fin 3) : Continuous (fun s : Fin 3 → ℝ => s i) := continuous_apply i
    have ho : ∀ᶠ s in 𝓝 r, s 1 < s 0 :=
      (isOpen_lt (hc 1) (hc 0)).mem_nhds (x:=r) h₃
    have ho' : ∀ᶠ s in 𝓝 r, s 2 < s 1 :=
      (isOpen_lt (hc 2) (hc 1)).mem_nhds (x:=r) h₂
    have hb : ∀ᶠ s in 𝓝 r, s 0 ∈ Ioo (p 0) (q 0) :=
      ((hc 0).continuousAt (x:=r)).eventually (Ioo_mem_nhds hu hv)
    filter_upwards [self_mem_nhdsWithin,ho.filter_mono nhdsWithin_le_nhds,
      ho'.filter_mono nhdsWithin_le_nhds,hb.filter_mono nhdsWithin_le_nhds] with s hs hA hB hC
    exact hn s ⟨hs.1,hs.2.1,hA.le,hB.le⟩ hC
  have hhi := gaussian15_local ha hr.1 hr.2.1 hm
  have hlo := threelevel18_distinct h₁ h₂ h₃
  omega

end Selection
