import Run18RootListTriple
import Orbit11Strip

/-! Use only the bounded integral for the radial scale in the angular residual. The functions agree on the whole open interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootdirect18F (k l m : ℕ) (α h u : ℝ) :=
  let d := orbit11Direct k l m α h u
  let a := orbit11A k l m u d ^ (α-1)
  let b := orbit11B k l m u d ^ (α-1)
  let c := orbit11C k l m u d ^ (α-1)
  a - b - u * (a - c)

theorem rootdirect18_eq (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    EqOn (rootdirect18F k l m α h) (orbit11Residual k l m α h) (Ioo 0 1) := by
  intro t ht
  have H : Orbit11Shape k l m t := ⟨hk,hm,ht.1,ht.2⟩
  unfold rootdirect18F orbit11Residual
  rw [orbit11_direct_eq H ha lo hi]

theorem rootdirect18_cont (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ContinuousOn (rootdirect18F k l m α h) (Ioo 0 1) :=
  (orbit11_residual_cont hk hm ha lo hi).congr (rootdirect18_eq ha hk hm lo hi)

theorem rootdirect18_set (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    rootdepth18Set (rootdirect18F k l m α h) 0 1 =
      {u : ℝ | Orbit11Root k l m α h u} := by
  rw [← rootlist18_residual (α := α) hk hl hm lo hi]
  ext t
  exact and_congr_right fun ht => iff_of_eq (congrArg (fun x : ℝ => x = 0)
    (rootdirect18_eq ha hk hm lo hi ht))

end Selection
