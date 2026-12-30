import ZoneCert
import ZoneFinal

/-! The remaining sufficient certificates are requested only for
the 32 explicitly defined functions of the scalar coordinate. -/
noncomputable section
open Set Real
namespace Selection

def zoneCertChain (G : ℝ → ℝ) (a : ℝ) : List (ℝ × ℝ) → Prop
  | [] => ZoneCertificate (fun y => zoneExit G y a)
  | (u,b)::xs => ZoneCertificate (fun y => zoneEntry G y (millsL (u-y)) a) ∧
      ZoneCertificate (fun y => zoneEntry G y (millsL (u-y)) b) ∧ zoneCertChain G b xs

def zoneCert32 : Prop :=
  let G := momentZoneG gridRate
  ZoneCertificate (fun y => zoneEntry G y 0 (-1.625)) ∧ zoneCertChain G (-1.625) zonePanels

theorem zone_chain_verified {G : ℝ → ℝ} {y a : ℝ} (hy : y ∈ Icc (-3:ℝ) 3)
    {xs : List (ℝ × ℝ)} (h : zoneCertChain G a xs) :
    zoneChecks (fun u => zoneEntry G y (millsL (u-y))) (zoneExit G y) a xs := by
  induction xs generalizing a with
  | nil =>
    rw [zoneCertChain] at h
    exact zone_cert_pos h hy
  | cons pair xs ih =>
    rcases pair with ⟨u,b⟩
    rw [zoneCertChain] at h
    exact ⟨zone_cert_pos h.1 hy,zone_cert_pos h.2.1 hy,ih h.2.2⟩

theorem zone_cert_grid (h : zoneCert32) : ∀ y ∈ Ioo (-3:ℝ) 3, gridTests y := by
  intro y hy
  have hy' := Ioo_subset_Icc_self hy
  exact ⟨zone_cert_pos h.1 hy',zone_chain_verified hy' h.2⟩

theorem PriceSolution.two_of_cert32 {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hN : 4 ≤ (positiveSupport p).card)
    (ht : zoneCert32) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_grid ha hN (zone_cert_grid ht)

end Selection
