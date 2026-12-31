import Orbit11Profile

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α u h d : ℝ}

/-- The scale is specified by a singleton inverse image on the open
entropy interval. No root selection for the angular variable occurs here. -/
def orbit11Radius (k l m : ℕ) (α h u : ℝ) : ℝ :=
  sInf {d | Orbit11Scale k l m α h u d}

def orbit11Residual (k l m : ℕ) (α h u : ℝ) : ℝ :=
  let d := orbit11Radius k l m α h u
  let a := orbit11A k l m u d ^ (α-1)
  let b := orbit11B k l m u d ^ (α-1)
  let c := orbit11C k l m u d ^ (α-1)
  a - b - u * (a - c)

structure Orbit11Root (k l m : ℕ) (α h u : ℝ) : Prop where
  shape : Orbit11Shape k l m u
  lo : log k < h
  hi : h < log ((k:ℝ)+l+m)
  pair : l = 0 → u = 1/2
  triple : 0 < l → orbit11Residual k l m α h u = 0

theorem Orbit11Shape.radius_eq (H : Orbit11Shape k l m u) (ha : 1 < α)
    (hs : Orbit11Scale k l m α h u d) : orbit11Radius k l m α h u = d := by
  have he : {e | Orbit11Scale k l m α h u e} = {d} := by
    ext e
    rw [mem_setOf_eq,mem_singleton_iff]
    exact ⟨fun h' => (H.power_strict ha).injOn (mem_Ici.mpr h'.1.le) (mem_Ici.mpr hs.1.le)
      (h'.2.trans hs.2.symm),fun eq => eq.symm ▸ hs⟩
  rw [orbit11Radius,he,csInf_singleton]

theorem Orbit11Root.scale (R : Orbit11Root k l m α h u) (ha : 1 < α) :
    Orbit11Scale k l m α h u (orbit11Radius k l m α h u) := by
  obtain ⟨d,hd,_⟩ := R.shape.scale_unique ha R.lo R.hi
  rwa [R.shape.radius_eq ha hd]

namespace Orbit11Block
variable (B : Orbit11Block n k l m)

theorem ray_power (ha : 1 < α) (u d : ℝ) :
    (∑ i, (B.ray u d i)^α) = orbit11Power k l m α u d :=
  B.sum _ _ _ (fun t => t ^ α) (Real.zero_rpow (zero_lt_one.trans ha).ne')

theorem ray_support (H : Orbit11Shape k l m u) (d : ℝ) :
    positiveSupport (B.ray u d) = B.support :=
  B.supported (H.score_pos d _) (H.score_pos d _) (H.score_pos d _)

theorem ray_entropy [NeZero n] (H : Orbit11Shape k l m u) (ha : 1 < α)
    (hs : Orbit11Scale k l m α h u d) : entropy α (B.ray u d) = h :=
  (entropy_fiber_eq_power (B.ray_law H.left u d) ha h).mpr
    ((B.ray_power ha u d).trans hs.2)

theorem ray_orbit (H : Orbit11Shape k l m u) (hd : 0 < d) :
    ∃ σ : Equiv.Perm (Fin n), B.ray u d = (canon B.bound).ray u d ∘ σ := by
  obtain ⟨hz,hy,hx⟩ := H.ordered hd
  exact B.perm _ hz hy hx

end Orbit11Block

def orbit11Law (α h u : ℝ) (hn : k+l+m ≤ n) :=
  (Orbit11Block.canon hn).ray u (orbit11Radius k l m α h u)

theorem Orbit11Root.sorted (R : Orbit11Root k l m α h u) (ha : 1 < α)
    (hn : k+l+m ≤ n) : Antitone (orbit11Law α h u hn) := by
  obtain ⟨hz,hy,hx⟩ := R.shape.ordered (R.scale ha).1
  exact Orbit11Block.canon_antitone hn hz.le hy.le hx.le

theorem Orbit11Root.support_size (R : Orbit11Root k l m α h u) (hn : k+l+m ≤ n) :
    (positiveSupport (orbit11Law α h u hn)).card = k+l+m := by
  rw [orbit11Law,(Orbit11Block.canon hn).ray_support R.shape,Orbit11Block.size]

theorem Orbit11Root.feasible [NeZero n] (R : Orbit11Root k l m α h u) (ha : 1 < α)
    (hn : k+l+m ≤ n) :
    Law (orbit11Law α h u hn) ∧ entropy α (orbit11Law α h u hn) = h :=
  ⟨(Orbit11Block.canon hn).ray_law R.shape.left _ _,
    (Orbit11Block.canon hn).ray_entropy R.shape ha (R.scale ha)⟩

end Selection
