import Orbit12Tie

/-! Transfer of a forced reversal to one more label, including
coexistence of a new full-support law with the old uniform winner. -/
noncomputable section
open Real Set
namespace Selection

variable {n k : ℕ} [NeZero n] {α w : ℝ}

/-- Manuscript Lemma 67. In this formulation n is the old dimension. -/
theorem lemma67
    (ha : 1 < α) (hk : 0 < k) (hd : k < n)
    (hw : w ∈ Ico 0 (orbit11UniformWidth k))
    (hprev : Orbit12Above n α w k)
    (ho : Orbit12Only n α k)
    (hu : Orbit12Only (n+1) α n) :
    ∃ j, (j=k ∨ j=n) ∧ Orbit12Only (n+1) α j ∧
       ∃ v ∈ Ico 0 (orbit11UniformWidth j), Orbit12Above (n+1) α v j := by
  have hk' := hd.le.trans (Nat.le_succ n)
  by_cases hx : Orbit12Only (n+1) α k
  · exact ⟨k,Or.inl rfl,hx,w,hw,orbit12_above_change ha (Nat.le_succ n) hprev hd.le⟩
  refine ⟨n,Or.inr rfl,hu,?_⟩
  have hwk : 0 ≤ orbit11UniformWidth k := hw.1.trans hw.2.le
  by_cases hfull : Orbit12Above (n+1) α (orbit11UniformWidth k) n
  · exact ⟨_,⟨hwk,orbit12_uniform_lt hk hd⟩,hfull⟩
  unfold Orbit12Above at hfull
  push_neg at hfull
  obtain ⟨q,hq,hc⟩ := hfull
  obtain ⟨t,ht,htc⟩ := orbit12_restrict ha (Nat.le_succ n) hq hc
  have hqk := htc.symm.trans (ho.2 t ht).1
  have hqlevel := orbit12_uniform_level ha hk hq hqk
  have hbad : ¬∀ p : Fin (n+1) → ℝ, Orbit12Winner false α (orbit11UniformWidth k) p →
      (positiveSupport p).card = k := fun h => hx (orbit12_only_of_size ha hk hk' h)
  push_neg at hbad
  obtain ⟨p,hp,hne⟩ := hbad
  have hs : n < (positiveSupport p).card := by
    apply lt_of_not_ge
    intro h
    obtain ⟨r,hr,he⟩ := orbit12_restrict ha (Nat.le_succ n) hp h
    exact hne (he.symm.trans (ho.2 r hr).1)
  have hs' : (positiveSupport p).card ≤ n+1 := by simpa using (positiveSupport p).card_le_univ
  have hpos := support_all_iff.mpr (show (positiveSupport p).card = n+1 by omega)
  have he : entropy α p = log k := (hp.level ha).symm.trans ((hq.level ha).trans hqlevel)
  obtain ⟨v,hv,_,hnew⟩ := orbit12_tie ha hk hd (Nat.le_succ n) ho hp hpos he
    (orbit12_uniform_lt hk hd)
  exact ⟨v,⟨hwk.trans hv.1.le,hv.2⟩,hnew⟩

end Selection
