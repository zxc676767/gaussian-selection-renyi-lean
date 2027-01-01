import Run18ForcedBracket

/-! Simultaneous control for all target exponents in a compact
subinterval of the nontrivial range. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Forced18Range (b c : ℝ) (S : Set ℕ) :=
  forced18Tail (forced18Fixed b c) ⊆ S ∧ S ⊆ drop18Dims b c

variable {η δ b c : ℝ}

theorem forced18_uniform (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ c ∈ Icc η (dagger18Z-floor18Z-η),
      ∀ S, Forced18Range b c S →
        IsLeast S (sInf S) ∧ |2*b*log (sInf S : ℕ)-(floor18Z+c)| < δ := by
  let ε := min (δ/5) (η/3)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have h1 : ε ≤ δ/5 := min_le_left _ _
  have h2 : ε ≤ η/3 := min_le_right _ _
  filter_upwards [drop18_ready he,(tendsto_order.mp (floor18_mesh_limit rare18_zero)).2 _ he]
    with b s hb
  intro c hc S hs
  obtain ⟨hm,hl,ht⟩ := s.bracket (by linarith only [h2,he,hc.1] : 2*ε ≤ c)
    (by linarith only [h2,hc.2]) hs.1 hs.2
  change 2*b*log 2 < ε at hb
  unfold floor18U at hl ht
  exact ⟨hm,abs_lt.mpr ⟨by linarith only [hl,h1,he],by linarith only [ht,hb,h1,he]⟩⟩

theorem forced18_valid (hb : 0 < b) (c : ℝ) (s : Bool) :
    Forced18Range b c (forced18Dims s b c) := by
  obtain ⟨h1,h2,h3⟩ := forced18_incl (c := c) hb
  have hl := (forced18_tail _).trans h1
  cases s
  · exact ⟨hl.trans h2,h3⟩
  exact ⟨hl,h2.trans h3⟩

theorem Forced18Range.permanent {S : Set ℕ} (h : Forced18Range b c S) :
    Forced18Range b c (forced18Tail S) :=
  ⟨fun _ hn _ hm => h.1 (fun k hk => hn k (hm.trans hk)),(forced18_tail S).trans h.2⟩

theorem forced18_fixed (hb : 0 < b) (c : ℝ) :
    Forced18Range b c (forced18Fixed b c) := by
  obtain ⟨h1,h2,h3⟩ := forced18_incl (c := c) hb
  exact ⟨forced18_tail _,h1.trans (h2.trans h3)⟩

theorem forced18_possible (hb : 0 < b) (c : ℝ) :
    Forced18Range b c (drop18Dims b c) :=
  ⟨(forced18_fixed hb c).1.trans (forced18_fixed hb c).2,Subset.rfl⟩

end Selection
