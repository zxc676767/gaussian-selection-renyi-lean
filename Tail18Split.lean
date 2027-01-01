import Tail18Small
import Orbit11Exception

/-! At any interior maximum below the final entropy band, the lowest
mass must lie strictly below the curvature cutoff. -/
noncomputable section
open Real Set
namespace Selection

variable {n j k l m : ℕ} [NeZero n] {p : Fin n → ℝ} {a h D : ℝ}

theorem tail18_full_size (ha : 1 < a) (hh : 0 < h) (hu : h < log n)
    (ho : Orbit11Opt true a h p) (K : Orbit11Pattern p k l m) :
    k+l+m = n ∧ ∀ i, 0 < p i := by
  obtain ⟨_,_,hpos⟩ := max_solution ha hh hu ho.1 ho.2.1 ho.2.2
  have hf : positiveSupport p = Finset.univ := by
    ext i
    simp [mem_positiveSupport,hpos i]
  exact ⟨by rw [← K.size,hf,Finset.card_univ,Fintype.card_fin],hpos⟩

theorem tail18_split (ha : 1 < a) (hh : 0 < h) (hj : j+1 < n)
    (hu : h ≤ log ((j:ℝ)+1))
    (hs : (a-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10)
    (ho : Orbit11Opt true a h p) :
    ∃ k l m x y z, Orbit11Levels p k l m x y z ∧
      k+l+m = n ∧ k ≤ j ∧ l ≤ 1 ∧ z < exp (-D) := by
  have hn' : (j:ℝ)+1 < n := by exact_mod_cast hj
  have hn := hu.trans_lt (log_lt_log (by positivity) hn')
  obtain ⟨k,l,m,S,u,hu',_,σ,hσ⟩ := (orbit11_opt_iff ha).mp ho
  have K : Orbit11Pattern p k l m := by rw [hσ]; exact (S.pattern ha hu').perm σ
  obtain ⟨he,hpos⟩ := tail18_full_size ha hh hn ho K
  rcases S.2.2 with ⟨hm,hl,hk⟩|⟨hm,hk,_,hr⟩
  · have : k = n := by omega
    exact (hn.ne (hk.trans (by rw [this]))).elim
  have hkj : k ≤ j := by
    by_contra! hjk
    have hjk' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k from hjk)
    exact (hk.trans_le hu).not_le (log_le_log (by positivity) hjk')
  change l ≤ 1 at hr
  have ht : ∃ x y z, Orbit11Levels p k l m x y z := by
    rcases K with ⟨_,_,hm',_⟩|L
    · exact (hm.ne' hm').elim
    exact L
  obtain ⟨x,y,z,L⟩ := ht
  refine ⟨k,l,m,x,y,z,L,he,hkj,hr,?_⟩
  by_contra! hz
  have hw : Full18Window p a D := by
    refine ⟨ha,hs,?_⟩
    intro i
    rcases L.cover i with e|e|e|e
    · exact hz.trans ((L.low.trans L.top).le.trans_eq e.symm)
    · exact hz.trans (L.low.le.trans_eq e.symm)
    · exact hz.trans_eq e.symm
    exact ((hpos i).ne' e).elim
  have hnk := (K.unique (hw.max_orbit ho hn)).1
  omega

end Selection

