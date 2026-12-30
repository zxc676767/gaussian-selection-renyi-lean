import ZoneQRule
import ZoneQNode
import ZoneJobs

/-! The quantities fed to the finite coefficient comparison are
explicit sums. They never call the true integral at a node. -/
noncomputable section
open Real Set
namespace Selection

structure ZonePlan where
  n : ℕ
  z : ℕ → ℝ
  w : ℕ → Fin 64 → ℝ
  x : ℕ → Fin 64 → ℝ

def ZonePlan.Valid (p : ZonePlan) (c : ℝ) : Prop :=
  -10 ≤ c ∧ p.z 0 = c ∧ p.z p.n = 20 ∧
  ∀ i < p.n, ZoneQPanel (p.z i) (p.z (i+1)) (p.w i) (p.x i)

def ZonePlan.value (p : ZonePlan) := zoneQRule p.n p.w p.x

def zoneRawF (G : ℝ → ℝ) (y t : ℝ) := G t * gaussianOmega (t-y)
def zoneRawM (G : ℝ → ℝ) (y t : ℝ) := G t * (gaussianOmega (t-y)*millsL (t-y))
def zoneRawQ (G : ℝ → ℝ) (y t : ℝ) := G t * (gaussianOmega (t-y)*millsQ (t-y))

def zoneApproxValue (G : ℝ → ℝ) (P : ℝ → ZonePlan) : ZoneJob → ℝ → ℝ
  | .line a b => fun y =>
    let u := zoneCutU a y
    let V := (P (a.getD (-10))).value
    let W := (P b).value
    let A := V (zoneRawF G y)
    zoneScalar y (V (zoneRawM G y)-u*A) (V (zoneRawQ G y)-momentZoneQ u*A) u (momentZoneQ u)
      (W (zoneRawF G y)) (W (zoneRawM G y))
  | .tail b => fun y =>
    let W := (P b).value
    zoneLastScalar y (W (zoneRawF G y)) (W (zoneRawM G y))

def zoneSamples (G : ℝ → ℝ) (P : ℝ → ZonePlan) (j : ZoneJob) (k : ℕ) :=
  zoneApproxValue G P j (3*cos (zoneAngle 384 k))

def ZonePlan.Accurate (p : ZonePlan) (G : ℝ → ℝ) (c y : ℝ) : Prop :=
  p.Valid c ∧ ∀ i < p.n, ∀ f ∈ ({zoneRawF G y,zoneRawM G y,zoneRawQ G y} : Set (ℝ → ℝ)),
    ZoneQApprox f (p.z i) (p.z (i+1))

def zoneReady (G : ℝ → ℝ) (P : ℝ → ZonePlan) (y : ℝ) : ZoneJob → Prop
  | .line a b => (∀ u ∈ a, u ≤ 3) ∧ (P (a.getD (-10))).Accurate G (a.getD (-10)) y ∧
      (P b).Accurate G b y
  | .tail b => (P b).Accurate G b y

variable {r G : ℝ → ℝ} {c y : ℝ} {p : ZonePlan}

theorem ZonePlan.Accurate.control (hr : MomentZoneRate r)
    (hp : p.Accurate (momentZoneG r) c y)
    {s : Set ℝ} (hs : MeasurableSet s) (he : s ∩ Ioc (-10) 20 = Ioc c 20)
    {f : ℝ → ℝ} (hf : f ∈ ({zoneRawF (momentZoneG r) y,zoneRawM (momentZoneG r) y,
      zoneRawQ (momentZoneG r) y} : Set (ℝ → ℝ))) (hd : ZoneQDom r f) :
    |p.value f - (∫ t in s, f t)| ≤ 1/10^50 := by
  obtain ⟨⟨h1,h2,h3,h4⟩,ha⟩ := hp
  exact zoneQ_rule_error hr hd hs (h1.trans_eq h2.symm) h3
    (by rwa [h2]) h4 (fun i hi => ha i hi f hf)

theorem ZonePlan.Accurate.cut (hr : MomentZoneRate r) (hy : |y| ≤ 3)
    {a : Option ℝ} (hp : p.Accurate (momentZoneG r) (a.getD (-10)) y) :
    let G := momentZoneG r
    let u := zoneCutU a y
    |p.value (zoneRawF G y) - zoneQF G u y| ≤ 1/10^50 ∧
    |p.value (zoneRawM G y) - zoneQM G u y| ≤ 1/10^50 ∧
    |p.value (zoneRawQ G y) - zoneQQ G u y| ≤ 1/10^50 := by
  have he : momentZoneCut (zoneCutU a y) y ∩ Ioc (-10) 20 = Ioc (a.getD (-10)) 20 := by
    cases a with
    | none => exact zoneQ_clip_zero y
    | some a => exact zoneQ_clip_mills hp.1.1 y
  have hs := momentZoneCut_meas (zoneCutU a y) y
  exact ⟨hp.control hr hs he (f := zoneRawF (momentZoneG r) y) (by simp) (zoneQ_f_dom hr hy),
    hp.control hr hs he (f := zoneRawM (momentZoneG r) y) (by simp) (zoneQ_m_dom hr hy),
    hp.control hr hs he (f := zoneRawQ (momentZoneG r) y) (by simp) (zoneQ_q_dom hr hy)⟩

end Selection
