import Orbit11PathOrder
import Orbit11Joins

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {k l m j r s n : ℕ} {α h u v d e : ℝ}

theorem orbit11_upper_leading (ha : 1 < α) (hk : j < k) (hn : k+1+m = j+1+s)
    (H : Orbit11Shape k 1 m u) (J : Orbit11Shape j 1 s v)
    (hd : Orbit11Scale k 1 m α h u d) (he : Orbit11Scale j 1 s α h v e) :
    orbit11A k 1 m u d < orbit11A j 1 s v e := by
  have hp := H.total d
  have hq := J.total e
  have hs := hd.2.trans he.2.symm
  simp only [orbit11Power,Nat.cast_one,one_mul] at hp hq hs
  obtain ⟨hC,hCB,hBA⟩ := J.ordered he.1
  have hk' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k from hk)
  have hn' : (k:ℝ)+m = j+s := by exact_mod_cast (show k+m = j+s by omega)
  exact orbit11_upper_join ha (Nat.cast_nonneg j) (Nat.cast_nonneg m)
    hk' (show (s:ℝ) = k-j+m by linarith only [hn']) hC.le
    (H.score_pos d _).le (H.score_pos d _).le hCB.le hBA hp hq hs

theorem orbit11_lower_leading (ha : 1 < α) (hl : l < r)
    (H : Orbit11Shape 1 l 1 u) (J : Orbit11Shape 1 r 1 v)
    (hd : Orbit11Scale 1 l 1 α h u d) (he : Orbit11Scale 1 r 1 α h v e) :
    orbit11A 1 l 1 u d < orbit11A 1 r 1 v e := by
  have hp := H.total d
  have hq := J.total e
  have hs := hd.2.trans he.2.symm
  simp only [orbit11Power,Nat.cast_one,one_mul] at hp hq hs
  obtain ⟨hC,hCB,hBA⟩ := J.ordered he.1
  have hr : (l:ℝ)+1 ≤ r := by exact_mod_cast (show l+1 ≤ r from hl)
  exact orbit11_lower_join ha (Nat.cast_nonneg l) hr hC
    (H.score_pos d _).le (H.score_pos d _).le hCB.le hBA.le hp hq hs

/-- Strict angular order on each individual arc. -/
theorem orbit11_first_strict (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    StrictMonoOn (fun u => orbit11A k l m u (orbit11Radius k l m α h u)) (Ioo 0 1) := by
  intro u hu v hv huv
  have H : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have J : Orbit11Shape k l m v := ⟨hk,hm,hv.1,hv.2⟩
  exact (orbit11_path ha hl H J (H.scale ha lo hi) (J.scale ha lo hi) huv).1

end Selection
