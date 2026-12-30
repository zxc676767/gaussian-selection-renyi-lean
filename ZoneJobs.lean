import ZoneApply

/-! The certificate index set, with a separate constructor for the final tail. -/
noncomputable section
namespace Selection

inductive ZoneJob
  | line (a : Option ℝ) (b : ℝ)
  | tail (b : ℝ)

def zoneWork (b : ℝ) : List (ℝ × ℝ) → List ZoneJob
  | [] => [.tail b]
  | (a,c)::xs => .line (some a) b :: .line (some a) c :: zoneWork c xs

def zoneJobs := ZoneJob.line none (-1.625) :: zoneWork (-1.625) zonePanels

theorem zoneJobs_count : zoneJobs.length = 32 := by rfl

def zoneCutU (a : Option ℝ) (y : ℝ) : ℝ :=
  match a with
  | none => 0
  | some u => millsL (u-y)

def zoneTruth (G : ℝ → ℝ) : ZoneJob → ℝ → ℝ
  | .line a b => fun y => zoneEntry G y (zoneCutU a y) b
  | .tail b => fun y => zoneExit G y b

theorem zoneWork_verified {G : ℝ → ℝ} {b : ℝ} {xs : List (ℝ × ℝ)}
    (h : ∀ j ∈ zoneWork b xs, ZoneCertificate (zoneTruth G j)) :
    zoneCertChain G b xs := by
  induction xs generalizing b with
  | nil => exact h (.tail b) (by simp [zoneWork])
  | cons p xs ih =>
    obtain ⟨a,c⟩ := p
    rw [zoneWork] at h
    exact ⟨h (.line (some a) b) (by simp),h (.line (some a) c) (by simp),
      ih (b := c) fun j hj => h j (by simp [hj])⟩

theorem zoneJobs_verified
    (h : ∀ j ∈ zoneJobs, ZoneCertificate (zoneTruth (momentZoneG gridRate) j)) :
    zoneCert32 := by
  exact ⟨h (.line none (-1.625)) (List.mem_cons_self ..),
    zoneWork_verified fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

end Selection
