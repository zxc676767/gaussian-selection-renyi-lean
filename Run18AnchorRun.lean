import Run18AnchorStart

/-! Each consecutive run of positive terminal differences only
needs a strict peak test at its first index. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {a b : ℝ}

theorem anchor18_run (ha : 1 < a) (hn : 2 ≤ n)
    (ht : ∀ i ∈ Icc 2 n, Anchor18Test i a) (he : relay18End n < a) :
    ∃ k, Relay18Mark (n+1) a k := by
  induction n,hn using Nat.le_induction with
  | base =>
    exact ⟨2,(anchor18_mark le_rfl he).mpr (ht 2 ⟨le_rfl,le_rfl⟩ ⟨he,Or.inl rfl⟩)⟩
  | succ n hn ih =>
    rcases le_or_gt a (relay18End n) with hl|hl
    · have hs : Anchor18Start (n+1) a :=
        ⟨he,Or.inr (by rwa [Nat.add_sub_cancel])⟩
      exact ⟨n+1,(anchor18_mark (by omega) he).mpr
        (ht (n+1) ⟨by omega,le_rfl⟩ hs)⟩
    obtain ⟨_,hm⟩ := ih (fun i hi => ht i ⟨hi.1,hi.2.trans (Nat.le_succ _)⟩) hl
    obtain ⟨j,_,hj⟩ := hm.transfer ha he
    exact ⟨j,hj⟩

theorem anchor18_no_two (ha : 1 < a) (s : Bool) :
    ¬ Jump18Reversal s 2 a := by
  intro h
  obtain ⟨j,hj,hj',_⟩ := (relay18_cross s ha).mp h
  omega

theorem anchor18_need (hb : 0 < b) (hn : 2 ≤ n)
    (h : ∀ i ∈ Icc 2 n, Terminal18Good i b) : Anchor18Test n (1+b) := by
  rintro ⟨he,hp⟩
  letI : NeZero n := ⟨by omega⟩
  have ha : 1 < 1+b := by linarith only [hb]
  have hc : ¬ Jump18Reversal true n (1+b) := by
    rcases hp with rfl|hp
    · exact anchor18_no_two ha true
    by_cases hx : n = 2
    · subst n;exact anchor18_no_two ha true
    have hi : n-1 ∈ Icc 2 n := ⟨by omega,by omega⟩
    intro hr
    have hh : Jump18Reversal true (n-1+1) (1+b) := by
      simpa only [show n-1+1=n by omega] using hr
    exact (not_lt.mpr hp) (((anchor18_rule hb hi.1).mp (h _ hi)).2.mp hh)
  exact (anchor18_first ha hn he hc).mp
    (((anchor18_rule hb hn).mp (h n ⟨hn,le_rfl⟩)).2.mpr he)

end Selection
