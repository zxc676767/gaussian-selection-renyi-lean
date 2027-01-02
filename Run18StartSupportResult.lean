import Run18StartSupportBinary
import Run18StartSupportMono

/-! An initial interval with strict support ordering against the binary winner, uniform in dimension and order over the specified ranges. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem startsupport18_result [NeZero n] {a : ℝ} (hn : 3 ≤ n) (hm : n ≤ m) (ha : 1 < a)
    (hb : a ≤ α) (hh : h ∈ Ioo 0 (startband18H m a)) :
    Peak18Exact n α h ∧ LowEnds18Minimum n α h ∧
    Orbit11Supports false n α h = {2} ∧
    ∀ r : ℕ, 2 < r → r ≤ n → list12Cost α h 2 < list12Cost α h r := by
  have ht : h ∈ Ioo 0 (startband18H n α) :=
    ⟨hh.1,hh.2.trans_le (startsupport18_mono hn hm ha hb)⟩
  have hu := ha.trans_le hb
  obtain ⟨hmx,hmn⟩ := startband18_result hn hu ht
  have he := lowends18_entropy hn (show h ∈ Ioo 0 (log 2) from
    ⟨ht.1,ht.2.trans (startband18_unit n α).2⟩)
  have hs := startsupport18_binary hu (Ioo_subset_Icc_self he) hmn
  exact ⟨hmx,hmn,hs,fun _ => startsupport18_strict hu ht.1 hs⟩

end Selection
