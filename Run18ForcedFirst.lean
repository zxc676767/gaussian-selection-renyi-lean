import Run18ForcedJump
import Run18RelayCross

/-! A one-sided estimate for the first unscaled reversal. The proof
makes no claim about the much finer equivalent in Theorem 41. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem forced18_first {w : ℝ} (hw : floor18Z < w) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ s, ∃ i, IsLeast (Jump18Dims s (1+b)) i ∧
      jump18First s (1+b) (1+b) = i+1 ∧ 2*b*log (↑(i+1) : ℝ) < w := by
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hw dagger18_point.bounds.1)
  obtain ⟨htw,htz⟩ := lt_min_iff.mp hu
  have hz := (tendsto_order.mp (floor18_mesh_limit rare18_zero)).2 _ (sub_pos.mpr htw)
  filter_upwards [self_mem_nhdsWithin,forced18_after ht,hz] with b hb h hmesh
  intro s
  have hb' : 0 < b := hb
  have ha : 1 < 1+b := by linarith only [hb']
  rcases jump18_first s ha le_rfl with ⟨_,he⟩|⟨i,hi,_,_,hl⟩
  · obtain ⟨hn,hz',_⟩ := rare18_mesh hb'
    have heq : rare18N b-1+1 = rare18N b := by omega
    exact (he (rare18N b-1) (by
      simpa only [heq] using h _ (htz.le.trans hz') s)).elim
  have hr : Jump18Reversal s (i+1) (1+b) := hl.1
  obtain ⟨k,hk,hki,_⟩ := (relay18_cross s ha).mp hr
  have hi' : 1 < i := by omega
  have hprev : floor18U i b < t := by
    by_contra! hh
    have heq : i-1+1 = i := by omega
    have hc : i-1 ∈ Jump18Dims s (1+b) := by
      change Jump18Reversal s (i-1+1) (1+b)
      letI : NeZero i := ⟨by omega⟩
      simpa only [heq] using h _ hh s
    exact (show i-1 < i by omega).not_le (hl.2 hc)
  have hi'' : 1 < i+1 := by omega
  have hlow := (floor18_mesh hi'' hb').1
  rw [Nat.add_sub_cancel] at hlow
  change 2*b*log 2 < w-t at hmesh
  refine ⟨i,hl,hi,?_⟩
  change floor18U (i+1) b < w
  linarith only [hlow,hprev,hmesh]

end Selection
