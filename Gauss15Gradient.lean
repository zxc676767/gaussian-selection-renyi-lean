import Gauss15Swap
import Gauss15Entries

noncomputable section
open Set Filter Complex
open scoped Topology
namespace Selection

def gauss15Vel (t : ℝ) (b : ℂ) :=
  gauss15U t 0 b * ((gauss15Edge 0 b+1/2*gauss15Edge b 0)/gauss15P 0 b*t)

theorem gauss15_vel (t : ℝ) (h : Gauss15Nonzero) {b : ℂ} (hb : (0,b) ∈ tube15) :
    HasDerivAt (fun z => (gauss15Arc t b z).u 0) (gauss15Vel t b) 0 := by
  have hd := gauss15_line split15X tube15_open hb (gauss15_safeA h) t
  have hX : ties15X split15X = 1 := rfl
  have hZ : ties15Z split15X = 1/2 := by
    change (1:ℂ) + -1/2 = 1/2
    norm_num
  have h0 : ties15X (0,b) = 0 := rfl
  have h1 : ties15Z (0,b) = b := zero_add _
  rw [hX,hZ,h0,h1,one_mul] at hd
  exact hd

theorem gauss15_vel_eq (t : ℝ) (h : Gauss15Nonzero) {b : ℂ} (hb : (0,b) ∈ tube15) :
    (gauss15Arc t b 0).g 0 * (gauss15Vel t b - gauss15Vel t b * (-1)) =
      (gauss15Arc t b 0).d 0 := by
  have hs : Gauss15Safe 0 b := by
    have hs := gauss15_safeA h (0,b) hb
    change Gauss15Safe 0 (0+b) at hs
    rwa [zero_add] at hs
  have hn : gauss15P 0 b ≠ 0 := by simpa using hs 1 ⟨zero_le_one,le_rfl⟩
  have hv := gauss15_v_mul t hs
  simp only [gauss15Arc,line15_zero,gauss15Pack,zero_add,Matrix.cons_val_zero]
  apply mul_left_cancel₀ hn
  rw [hv]
  simp only [gauss15Vel,gauss15K,gauss15G,sub_zero,neg_zero]
  field_simp
  ring

theorem gauss15_gap (t : ℝ) (h : Gauss15Nonzero) {b : ℂ} (hb : (0,b) ∈ tube15) :
    HasDerivAt (fun z => (gauss15Arc t b z).u 0-(gauss15Arc t b z).u 1)
      (gauss15Vel t b-gauss15Vel t b * (-1)) 0 := by
  have d := gauss15_vel t h hb
  have dm : HasDerivAt (fun z => (gauss15Arc t b z).u 0) (gauss15Vel t b) (-0) :=
    by rwa [neg_zero]
  have he : (fun z => (gauss15Arc t b z).u 1) = (fun z => (gauss15Arc t b (-z)).u 0) := by
    funext z
    rw [gauss15_reflect]
    rfl
  have dr : HasDerivAt (fun z => (gauss15Arc t b z).u 1) (gauss15Vel t b * (-1)) 0 := by
    rw [he]
    exact dm.comp 0 (hasDerivAt_id' (0:ℂ)).neg
  exact d.sub dr

end Selection