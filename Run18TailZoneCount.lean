import Run18TailZoneDecision

/-! Recover the exact set of optimizers and its labelled count from the two returned integers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

def tailzone18Total (n : ℕ) (z : ℕ × ℕ) :=
  if z.2 = z.1 then (n+1)*n.choose z.1 else (n+1)*(n+1).choose z.2

theorem tailzone18_set {z : ℕ × ℕ} (ha : 1 < a) (hv : tailzone18Valid n a h z) :
    {p : Fin (n+1) → ℝ | Orbit11Opt false a h p} =
      tailtie18Orbit n z.1 a h ∪ tailtie18Orbit n z.2 a h := by
  obtain ⟨hd,_,⟨he,ht⟩|⟨he,ht⟩⟩ := hv
  · rw [he,union_self]
    exact Set.ext fun p => ht.1 p
  exact tailtie18_union hd (by omega) ha ht

theorem tailzone18_count {z : ℕ × ℕ} (ha : 1 < a) (hv : tailzone18Valid n a h z) :
    {p : Fin (n+1) → ℝ | Orbit11Opt false a h p}.ncard = tailzone18Total n z := by
  obtain ⟨hd,_,⟨he,ht⟩|⟨he,ht⟩⟩ := hv
  · rw [tailzone18Total,if_pos he]
    exact tailreg18_count ht
  rw [tailzone18Total,if_neg (by omega),he]
  rw [he] at ht
  exact tailtie18_count hd ha ht

end Selection
