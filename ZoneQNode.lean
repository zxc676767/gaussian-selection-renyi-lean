import ZoneQMoments
import ZoneQError
import ZoneProof

/-! For real nodes in the bounded region, absolute accuracy of the
truncated moments alone implies the required node accuracy. All size
bounds below are consequences of the rate hypotheses. -/
noncomputable section
namespace Selection

variable {r : ℝ → ℝ}

theorem zoneQ_entry (hr : MomentZoneRate r) {y u b A B C F M : ℝ}
    (hy : |y| ≤ 3) (hu : 0 ≤ u) (hu' : u ≤ 8)
    (ha : |A-zoneQF (momentZoneG r) u y| ≤ 1/10^50)
    (hb : |B-zoneQM (momentZoneG r) u y| ≤ 1/10^50)
    (hc : |C-zoneQQ (momentZoneG r) u y| ≤ 1/10^50)
    (hf : |F-momentZoneF (momentZoneG r) b y| ≤ 1/10^50)
    (hm : |M-momentZoneM (momentZoneG r) b y| ≤ 1/10^50) :
    |zoneScalar y (B-u*A) (C-momentZoneQ u*A) u (momentZoneQ u) F M -
      zoneEntry (momentZoneG r) y u b| < 1/10^27 := by
  obtain ⟨hA,hB,hC⟩ := zoneQ_reference hr hy u
  have hh := zoneQ_reference hr hy (millsL (b-y))
  rw [zoneQF_mills,zoneQM_mills] at hh
  rw [zoneEntry,zoneQ_D (momentZoneG_kernel hr),zoneQ_R (momentZoneG_kernel hr)]
  exact zoneQ_scalar hy (by rwa [abs_of_nonneg hu]) (zoneQ_q hu hu')
    (zoneQ_one hA ha) (zoneQ_one hB hb) (zoneQ_one hC hc)
    (zoneQ_one hh.1 hf) (zoneQ_one hh.2.1 hm)

theorem zoneQ_exit (hr : MomentZoneRate r) {y b F M : ℝ}
    (hy : |y| ≤ 3)
    (hf : |F-momentZoneF (momentZoneG r) b y| ≤ 1/10^50)
    (hm : |M-momentZoneM (momentZoneG r) b y| ≤ 1/10^50) :
    |zoneLastScalar y F M - zoneExit (momentZoneG r) y b| < 1/10^27 := by
  have hh := zoneQ_reference hr hy (millsL (b-y))
  rw [zoneQF_mills,zoneQM_mills] at hh
  exact zoneQ_last hy (zoneQ_one hh.1 hf) (zoneQ_one hh.2.1 hm)

end Selection
