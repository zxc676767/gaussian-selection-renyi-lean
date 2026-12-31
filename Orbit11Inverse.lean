import Orbit11Represent
import Orbit11Leading
import Orbit11Direct
import Orbit11Arc

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h x y z u d : ℝ} {p : Fin n → ℝ}

def orbit11Leading (k l m : ℕ) (α h u : ℝ) :=
  orbit11A k l m u (orbit11Direct k l m α h u)

def orbit11Inverse (k l m : ℕ) (α h x : ℝ) :=
  if l = 0 then 1/2 else orbit11Length (fun v => orbit11Leading k l m α h v < x)

theorem orbit11_leading_strict (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    StrictMonoOn (orbit11Leading k l m α h) (Ioo 0 1) := by
  intro u hu v hv he
  have H : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have J : Orbit11Shape k l m v := ⟨hk,hm,hv.1,hv.2⟩
  rw [orbit11Leading,orbit11Leading,orbit11_direct_eq H ha lo hi,
    orbit11_direct_eq J ha lo hi]
  exact orbit11_first_strict ha hk hl hm lo hi hu hv he

theorem orbit11_inverse (ha : 1 < α) (H : Orbit11Shape k l m u)
    (hs : Orbit11Scale k l m α h u d) (hu : l = 0 → u = 1/2) :
    orbit11Inverse k l m α h (orbit11A k l m u d) = u := by
  by_cases hl : l = 0
  · rw [orbit11Inverse,if_pos hl]
    exact (hu hl).symm
  obtain ⟨lo,hi⟩ := H.scale_range ha hs
  have hm := orbit11_leading_strict ha H.left (Nat.pos_of_ne_zero hl) H.right lo hi
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨H.middle,H.bound⟩
  have he : orbit11A k l m u d = orbit11Leading k l m α h u :=
    by rw [orbit11Leading,orbit11_direct_scale H ha hs]
  rw [he,orbit11Inverse,if_neg hl]
  exact orbit11_length_cut hu' (fun v hv => hm.lt_iff_lt hv hu')

theorem Orbit11Levels.inverse [NeZero n] (L : Orbit11Levels p k l m x y z)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    let u := orbit11Inverse k l m α h x
    let d := orbit11Direct k l m α h u
    u ∈ Ioo (0:ℝ) 1 ∧ 0 < d ∧ p = L.block.ray u d ∧
      gaussianWidth p = orbit11Value k l m u d := by
  obtain ⟨u,d,H,hd,hu,hr⟩ := L.represent hp
  have hs := L.at_scale ha hp he hd hr
  have hx := L.recover_first hr
  have h' := orbit11_inverse ha H hs hu
  rw [hx] at h'
  dsimp only
  rw [h',orbit11_direct_scale H ha hs]
  exact ⟨⟨H.middle,H.bound⟩,hd,hr,
    (congrArg gaussianWidth hr).trans (L.block.arc_value H hd)⟩

end Selection
