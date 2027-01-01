import Run18DropWindow

/-! The set of ratios is finite although both entropy levels vary.
The supremum is a maximum even when either entropy level admits ties. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def drop18Set (n : ℕ) [NeZero n] (b : ℝ) : Set ℝ :=
  {x | ∃ (a c : ℝ) (p q : Fin n → ℝ), 0 < a ∧ a < c ∧ c ≤ log n ∧
    Orbit11Opt false (1+b) a p ∧ Orbit11Opt false (1+b) c q ∧ x = drop18Ratio p q}

def drop18D (n : ℕ) [NeZero n] (b : ℝ) := sSup (drop18Set n b)

variable {b a c : ℝ} {n : ℕ} [NeZero n]

theorem drop18_finite (n : ℕ) [NeZero n] (b : ℝ) : (drop18Set n b).Finite := by
  let r : ℕ × ℕ → ℝ := fun z => (z.1:ℝ)/z.2
  apply (((Set.finite_Iic n).prod (Set.finite_Iic n)).image r).subset
  rintro _ ⟨_,_,p,q,_,_,_,_,_,rfl⟩
  have h (f : Fin n → ℝ) : (positiveSupport f).card ≤ n := by
    simpa using (positiveSupport f).card_le_univ
  exact ⟨((positiveSupport p).card,(positiveSupport q).card),⟨h p,h q⟩,rfl⟩

theorem drop18_realized (hb : 0 < b) (ha : 0 < a) (hc : a < c) (hn : c ≤ log n) :
    ∃ p q : Fin n → ℝ, Orbit11Opt false (1+b) a p ∧ Orbit11Opt false (1+b) c q ∧
      drop18Ratio p q ∈ drop18Set n b := by
  have ho : 1 < 1+b := by linarith only [hb]
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) false ho ⟨ha.le,hc.le.trans hn⟩
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) false ho ⟨ha.le.trans hc.le,hn⟩
  exact ⟨p,q,hp,hq,a,c,p,q,ha,hc,hn,hp,hq,rfl⟩

omit [NeZero n] in
theorem drop18_log (hn : 1 < n) : log 2 ≤ log n :=
  log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))

theorem drop18_max (hb : 0 < b) (hn : 1 < n) : IsGreatest (drop18Set n b) (drop18D n b) := by
  obtain ⟨p,q,_,_,hm⟩ := drop18_realized hb drop18_mid.1 drop18_mid.2 (drop18_log hn)
  have hf := drop18_finite n b
  obtain ⟨x,hx,he⟩ := hf.toFinset.exists_max_image id ⟨_,hf.mem_toFinset.mpr hm⟩
  have hg : IsGreatest (drop18Set n b) x :=
    ⟨hf.mem_toFinset.mp hx,fun _ h => he _ (hf.mem_toFinset.mpr h)⟩
  rw [drop18D,hg.csSup_eq]
  exact hg

end Selection
