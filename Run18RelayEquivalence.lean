import Run18RelayStep

/-! A converse to the one-step criterion. When the old threshold is
inside the tested order interval, the strict peak condition is also
necessary. The reverse implication needs no new uniform witness. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Relay18Signs (n : ℕ) [NeZero n] (b c : ℝ) : Prop :=
  ∀ a ∈ Ioo 1 c, ∀ s, Jump18Reversal s n a ↔ Orbit12Rel s b a

variable {n : ℕ} [NeZero n] {b c : ℝ}

theorem relay18_peak_necessary (hb : 1 < b)
    (ho : ¬ Jump18Reversal true n b) (hh : Jump18Reversal true (n+1) b) :
    ∃ u ∈ Ico (0:ℝ) (orbit11UniformWidth n), b < orbit12Cut (n+1) n u := by
  obtain ⟨u,v,hu,huv,hv,h,_⟩ := (relay18_last hb hh).resolve_left ho
  exact ⟨u,⟨hu,huv.trans_le hv⟩,h⟩

theorem Relay18Signs.test (h : Relay18Signs n b c) (hn : 2 ≤ n)
    (hb : b ∈ Ioo 1 c) (he : relay18End n < b)
    (hh : Relay18Signs (n+1) (relay18End n) c) :
    Relay18Test n b := by
  have ho : ¬ Jump18Reversal true n b :=
    fun hr => (lt_irrefl b) ((h b hb true).mp hr)
  have hr := (hh b hb true).mpr he
  obtain ⟨u,hu,hq⟩ := relay18_peak_necessary hb.1 ho hr
  refine ⟨he,relay18_necessary hn ?_,u,⟨hu.1,hu.2.le⟩,hq⟩
  intro a ha hx
  exact ha.2.not_le ((hh a ⟨ha.1,(ha.2.trans he).trans hb.2⟩ false).mp hx)

theorem Relay18Rule.iff_test (h : Relay18Rule n b c) (hn : 2 ≤ n)
    (hb : b ∈ Ioo 1 c) (he : relay18End n < b) :
    Relay18Signs (n+1) (relay18End n) c ↔ Relay18Test n b := by
  have hs : Relay18Signs n b c := fun a ha => (h a ha).1
  exact ⟨hs.test hn hb he,fun ht a ha => (h.step hn ht a ha).1⟩

end Selection
