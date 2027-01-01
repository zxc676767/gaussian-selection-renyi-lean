import Run18AnchorEarly

/-! Equality at a terminal height is sensitive to a second contact
even if the two crossing values coincide. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {c : ℝ}

theorem anchor18_contact (hn : 2 ≤ n)
    (h : ∀ a ∈ Ioo 1 c, Anchor18Check n a) (he : relay18End n < c) :
    Anchor18Contact n := by
  have ha := anchor18_end hn
  have hr := (h _ ⟨ha,he⟩).2.1 rfl
  obtain ⟨k,hk,hd,u,v,hu,hv,hw,h₁,h₂⟩ := (relay18_cross false ha).mp hr
  change orbit12Cut (n+1) k v ≤ relay18End n at h₂
  have hd' := Nat.le_of_lt_succ hd
  refine ⟨k,hk,hd',u,v,hu,hv,hw,h₁,h₂.eq_or_lt.resolve_right ?_⟩
  intro ht
  exact (anchor18_early h k hk hd' u v hu hv hw
    (lt_min (ht.trans he) ht)).not_le (h₂.trans h₁)

theorem Anchor18Contact.jump (h : Anchor18Contact n) (hn : 2 ≤ n) :
    Jump18Reversal false (n+1) (relay18End n) := by
  obtain ⟨k,hk,hd,u,v,hu,hv,hw,h₁,h₂⟩ := h
  exact (relay18_cross false (anchor18_end hn)).mpr
    ⟨k,hk,Nat.lt_succ_of_le hd,u,v,hu,hv,hw,h₁,h₂.le⟩

def Anchor18Diagram (n : ℕ) (c : ℝ) : Prop :=
  Anchor18Rise n c ∧ (relay18End n < c → Anchor18Contact n) ∧
    (Anchor18Block n → c ≤ 1+envelope18Peak n)

theorem anchor18_diagram (hn : 2 ≤ n) :
    (∀ a ∈ Ioo 1 c, Anchor18Check n a) ↔ Anchor18Diagram n c := by
  constructor
  · intro h
    exact ⟨anchor18_early h,anchor18_contact hn h,
      (anchor18_block hn).mp (fun a ha => (h a ha).2.2.2)⟩
  rintro ⟨hl,he,hp⟩ a ha
  refine ⟨hl.low ha.1 ha.2,?_,hl.weak ha.1 ha.2,(anchor18_block hn).mpr hp a ha⟩
  rintro rfl
  exact (he ha.2).jump hn

end Selection
