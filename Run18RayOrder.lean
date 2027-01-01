import Run18RayMove
import Orbit12Mix

/-! Optimality of every one-leader law is a relatively closed
ray of orders above one. The test compares power sums of fixed laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def ray18Orders (n : ℕ) [NeZero n] := {a : ℝ | 1 < a ∧ Ray18All n a}
def ray18Tau (n : ℕ) [NeZero n] := sInf (ray18Orders n)

variable {n : ℕ} [NeZero n] {a b : ℝ}

theorem ray18_sufficient (ha : 1 < a) (hr : Peak18Range n a) : Ray18All n a := by
  intro h hh
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
  exact ⟨q,hq,peak18_pattern ha hh hr q hq⟩

theorem ray18_top (n : ℕ) [NeZero n] : triadOrder ∈ ray18Orders n := by
  have ha : 1 < triadOrder := by linarith only [triad_interval.1]
  exact ⟨ha,ray18_sufficient ha (Or.inr (Or.inl le_rfl))⟩

theorem ray18_bounds (n : ℕ) [NeZero n] :
    1 ≤ ray18Tau n ∧ ray18Tau n ≤ triadOrder := by
  have hl : ∀ a ∈ ray18Orders n, 1 ≤ a := fun _ h => h.1.le
  have ht := ray18_top n
  exact ⟨le_csInf ⟨_,ht⟩ hl,csInf_le ⟨1,hl⟩ ht⟩

theorem ray18_earlier (ht : ray18Tau n < b) :
    ∃ a ∈ ray18Orders n, a < b :=
  exists_lt_of_csInf_lt ⟨_,ray18_top n⟩ ht

theorem ray18_above (ht : ray18Tau n < b) : Ray18All n b := by
  obtain ⟨_,h,ha⟩ := ray18_earlier ht
  exact h.2.mono h.1 ha

theorem ray18_closed (hn : 1 < n) (ha : 1 < a) (ht : ray18Tau n ≤ a) :
    Ray18All n a := by
  apply (ray18_valid hn ha).mp
  intro p hp hQ
  refine ⟨hp,rfl,isMinOn_iff.mpr ?_⟩
  rintro q ⟨hq,hw⟩
  apply (orbit12_power ha hp hq).mpr
  have hc (r : Fin n → ℝ) :
      Tendsto (fun x : ℝ => ∑ i, r i ^ x) (𝓝[>] a) (𝓝 (∑ i, r i ^ a)) := by
    have he : ContinuousOn (fun x : ℝ => ∑ i, r i ^ x) (Ioi 0) :=
      continuousOn_finset_sum _ (fun i _ => continuousOn_const.rpow
        continuousOn_id (fun _ hx => Or.inr hx))
    exact (he.continuousAt (Ioi_mem_nhds (zero_lt_one.trans ha))).continuousWithinAt
  apply le_of_tendsto_of_tendsto (hc q) (hc p)
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hab : a < b := hb
  have hb' := ha.trans hab
  have hw' := (ray18_valid hn hb').mpr (ray18_above (ht.trans_lt hab)) p hp hQ
  have hm : IsMinOn (entropy b) {r | Law r ∧ gaussianWidth r = gaussianWidth p} p := hw'.2.2
  exact (orbit12_power hb' hp hq).mp (isMinOn_iff.mp hm q ⟨hq,hw⟩)

theorem ray18_iff (hn : 1 < n) (ha : 1 < a) :
    Ray18All n a ↔ ray18Tau n ≤ a :=
  ⟨fun h => csInf_le (show BddBelow (ray18Orders n) from
    ⟨1,fun _ h' => h'.1.le⟩) (show a ∈ ray18Orders n from ⟨ha,h⟩),ray18_closed hn ha⟩

end Selection
