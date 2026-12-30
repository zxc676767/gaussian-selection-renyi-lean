import ZoneMesh
import ZoneJobs

/-! Each supporting and endpoint cutoff has an explicit position on
the fixed mesh. This also discharges the upper cutoff condition. -/
noncomputable section
namespace Selection

def zoneMarked : ZoneJob → Prop
  | .line a b => (∀ u ∈ a, u ≤ 3) ∧ ZoneMark (a.getD (-10)) ∧ ZoneMark b
  | .tail b => ZoneMark b

def zoneMarkedChain (b : ℝ) : List (ℝ × ℝ) → Prop
  | [] => ZoneMark b
  | (a,c)::xs => ZoneMark b ∧ ZoneMark a ∧ a ≤ 3 ∧ zoneMarkedChain c xs

set_option maxHeartbeats 3000000 in
theorem zone_marked_concrete : zoneMarkedChain (-1.625) zonePanels := by
  unfold zonePanels
  simp only [zoneMarkedChain]
  exact ⟨
    ⟨by norm_num,8,by decide,by rw [zoneZ,show zoneTick 8 = -4875 by decide];norm_num⟩,
    ⟨by norm_num,10,by decide,by rw [zoneZ,show zoneTick 10 = -3750 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,11,by decide,by rw [zoneZ,show zoneTick 11 = -3375 by decide];norm_num⟩,
    ⟨by norm_num,12,by decide,by rw [zoneZ,show zoneTick 12 = -3000 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,14,by decide,by rw [zoneZ,show zoneTick 14 = -2025 by decide];norm_num⟩,
    ⟨by norm_num,16,by decide,by rw [zoneZ,show zoneTick 16 = -1125 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,18,by decide,by rw [zoneZ,show zoneTick 18 = -600 by decide];norm_num⟩,
    ⟨by norm_num,19,by decide,by rw [zoneZ,show zoneTick 19 = 0 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,20,by decide,by rw [zoneZ,show zoneTick 20 = 225 by decide];norm_num⟩,
    ⟨by norm_num,21,by decide,by rw [zoneZ,show zoneTick 21 = 450 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,22,by decide,by rw [zoneZ,show zoneTick 22 = 570 by decide];norm_num⟩,
    ⟨by norm_num,23,by decide,by rw [zoneZ,show zoneTick 23 = 675 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,24,by decide,by rw [zoneZ,show zoneTick 24 = 720 by decide];norm_num⟩,
    ⟨by norm_num,26,by decide,by rw [zoneZ,show zoneTick 26 = 780 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,27,by decide,by rw [zoneZ,show zoneTick 27 = 840 by decide];norm_num⟩,
    ⟨by norm_num,28,by decide,by rw [zoneZ,show zoneTick 28 = 900 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,29,by decide,by rw [zoneZ,show zoneTick 29 = 1050 by decide];norm_num⟩,
    ⟨by norm_num,30,by decide,by rw [zoneZ,show zoneTick 30 = 1200 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,31,by decide,by rw [zoneZ,show zoneTick 31 = 1500 by decide];norm_num⟩,
    ⟨by norm_num,32,by decide,by rw [zoneZ,show zoneTick 32 = 1875 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,34,by decide,by rw [zoneZ,show zoneTick 34 = 2400 by decide];norm_num⟩,
    ⟨by norm_num,35,by decide,by rw [zoneZ,show zoneTick 35 = 3000 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,36,by decide,by rw [zoneZ,show zoneTick 36 = 3750 by decide];norm_num⟩,
    ⟨by norm_num,37,by decide,by rw [zoneZ,show zoneTick 37 = 4500 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,38,by decide,by rw [zoneZ,show zoneTick 38 = 5250 by decide];norm_num⟩,
    ⟨by norm_num,39,by decide,by rw [zoneZ,show zoneTick 39 = 6000 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,40,by decide,by rw [zoneZ,show zoneTick 40 = 6750 by decide];norm_num⟩,
    ⟨by norm_num,41,by decide,by rw [zoneZ,show zoneTick 41 = 7500 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,42,by decide,by rw [zoneZ,show zoneTick 42 = 8250 by decide];norm_num⟩,
    ⟨by norm_num,43,by decide,by rw [zoneZ,show zoneTick 43 = 9000 by decide];norm_num⟩,by norm_num,
    ⟨by norm_num,44,by decide,by rw [zoneZ,show zoneTick 44 = 10500 by decide];norm_num⟩⟩

theorem zone_marked_chain {xs : List (ℝ × ℝ)} {b : ℝ} (h : zoneMarkedChain b xs) :
    ZoneMark b ∧ ∀ j ∈ zoneWork b xs, zoneMarked j := by
  induction xs generalizing b with
  | nil =>
    exact ⟨h,by
      intro j hj
      have hj' : j = .tail b := by simpa [zoneWork] using hj
      subst j
      exact h⟩
  | cons p xs ih =>
    rcases p with ⟨a,c⟩
    rw [zoneMarkedChain] at h
    obtain ⟨hb,ha,hu,ht⟩ := h
    obtain ⟨hc,hi⟩ := ih ht
    have h3 : ∀ u ∈ some a, u ≤ 3 := by simpa using hu
    rw [zoneWork,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨hb,⟨h3,ha,hb⟩,⟨h3,ha,hc⟩,hi⟩

theorem zone_marked_all : ∀ j ∈ zoneJobs, zoneMarked j := by
  obtain ⟨hb,hi⟩ := zone_marked_chain zone_marked_concrete
  rw [zoneJobs,List.forall_mem_cons]
  exact ⟨⟨by simp,zone_first_mark,hb⟩,hi⟩

end Selection
