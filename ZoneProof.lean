import ZoneChain
import ZoneClear
import MomentZoneMean
import MomentZoneSupport

/-! The entire bounded-region condition in support size at least four
is reduced to functions of y alone. The tests below involve no labels,
offset lists, unspecified comparison functions or auxiliary inequalities. -/
noncomputable section
open Real Set
namespace Selection

def zoneEntry (G : ℝ → ℝ) (y u b : ℝ) := zoneScalar y (momentZoneD G u y)
  (momentZoneR G u y) u (momentZoneQ u) (momentZoneF G b y) (momentZoneM G b y)

def zoneExit (G : ℝ → ℝ) (y b : ℝ) := zoneLastScalar y (momentZoneF G b y) (momentZoneM G b y)

def zoneTests (G : ℝ → ℝ) (y : ℝ) : Prop :=
  zone32 (zoneEntry G y 0) (fun a => zoneEntry G y (millsL (a-y))) (zoneExit G y)

theorem zone_conclude {G : ℝ → ℝ} {y m Q : ℝ}
    (hg : MomentZoneKernel G) (hy : y ∈ Ioo (-3:ℝ) 3) (hm : 0 < m)
    (hs : ∀ u : ℝ, 0 ≤ u → momentZoneR G u y * (m-u) ≤
      momentZoneD G u y * (Q-momentZoneQ u))
    (ht : m^2-1 < Q) (hv : zoneTests G y) : 0 < zoneMargin y m Q := by
  have hw := zoneWeight_pos hy
  let w := fun b => momentZoneMean G b y
  let f := fun u => zoneLine y (momentZoneD G u y) (momentZoneR G u y) u (momentZoneQ u)
  have he (u b : ℝ) (h : 0 < zoneEntry G y u b) : 0 < f u (w b) :=
    (zoneScalar_iff (momentZoneF_pos hg b y)).mp h
  have hinter (u a b : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ f u a) (hb : 0 < f u b)
      (ham : a < m) (hmb : m ≤ b) : 0 < zoneMargin y m Q := by
    have hd := momentZoneD_pos hg u y
    exact zone_from_line hw hd (hs u hu) (zone_interpolate hw hd ha hb ham hmb)
  apply zone32_use (w := w) (m := m) hv
  · intro b h hb
    refine hinter 0 0 (w b) le_rfl ?_ (he _ _ h) hm hb
    simp [f,zoneLine,momentZoneQ]
  · intro a b c hb hc h1 h2
    exact hinter (millsL (a-y)) (w b) (w c) (millsL_pos _).le
      (he _ _ hb).le (he _ _ hc) h1 h2
  intro a h ha
  exact zone_from_tail hw ht (zone_after hw (momentZoneMean_pos hg a y) ha.le
    ((zoneLastScalar_iff (momentZoneF_pos hg a y)).mp h))

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem zone_gaussian_margin (hp : Law p) {r : ℝ → ℝ} (hr : MomentZoneRate r)
    {z : ℝ} (henv : ∀ t, tiltEnv t * gaussianOmega t ≤
      deriv (fun x => log (gaussianK p v (z+x))) t)
    {y : ℝ} (hy : y ∈ Ioo (-3:ℝ) 3) (htest : zoneTests (momentZoneG r) y) :
    0 < tiltMargin (fun t => gaussianJ p v (z+t)) 0.23 0.091 y := by
  obtain ⟨h0,h1,h2⟩ := momentZone_gaussian_tail hp v z y
  apply zone_raw (J := fun t => gaussianJ p v (z+t)) (y := y) h0
  apply zone_conclude (momentZoneG_kernel hr) hy (div_pos h1 h0) _ h2 htest
  intro u hu
  exact zone_support_normalize h0 (momentZone_gaussian hp hr henv hu y)

theorem PriceSolution.two_of_reference_tests (hs : PriceSolution α h p v)
    (ha : triadOrder ≤ α) (hN : 4 ≤ (positiveSupport p).card)
    {r : ℝ → ℝ} (hr : MomentZoneRate r)
    (htest : ∀ y ∈ Ioo (-3:ℝ) 3, zoneTests (momentZoneG r) y) :
    (positiveMasses p).card ≤ 2 := by
  apply hs.two_of_weighted_moment ha hN
  intro _ _ _ _ _ _ _ _ _ _ _ _ z henv y hy
  exact zone_gaussian_margin hs.law hr henv hy (htest y hy)

end Selection
