import Quad10Hol
import Quad10Trim
import ZoneQAffine
import ZoneFixed
import ZoneQRule

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def quad10Z (a : ℝ) (i : ℕ) := a+(12-a)*i/16
def quad10W (a : ℝ) (i : ℕ) (j : Fin 64) := (quad10Z a (i+1)-quad10Z a i)/2 * zoneW j
def quad10X (a : ℝ) (i : ℕ) (j : Fin 64) :=
  (quad10Z a (i+1)-quad10Z a i)/2 * zoneX j + (quad10Z a (i+1)+quad10Z a i)/2
def quad10Sum (x a : ℝ) (f : ℝ → ℝ) :=
  zoneQRule 16 (quad10W a) (quad10X a) (fun t => arc10W x t*f t)

theorem quad10_panels {a : ℝ} (ha : a ∈ Icc (-12:ℝ) 5) {i : ℕ} (hi : i < 16) :
    ZoneQPanel (quad10Z a i) (quad10Z a (i+1)) (quad10W a i) (quad10X a i) ∧
    PanelRange (quad10Z a i) (quad10Z a (i+1)) := by
  have hn : (i:ℝ)+1 ≤ 16 := by exact_mod_cast (show i+1 ≤ 16 by omega)
  have ht : 0 ≤ 12-a := by linarith only [ha.2]
  have hb : quad10Z a i < quad10Z a (i+1) := by
    simp only [quad10Z,Nat.cast_add,Nat.cast_one]
    linarith only [ha.2]
  have hl : quad10Z a (i+1)-quad10Z a i ≤ 3/2 := by
    simp only [quad10Z,Nat.cast_add,Nat.cast_one]
    linarith only [ha.1]
  refine ⟨zoneQ_affine zone_fixed_rule hb hl,quad10_box ?_ ?_ hl⟩
  · unfold quad10Z
    linarith only [ha.1,mul_nonneg ht (Nat.cast_nonneg (α := ℝ) i)]
  simp only [quad10Z,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hn ht]

theorem quad10_sum_err {a x : ℝ} (ha : a ∈ Icc (-12:ℝ) 5) (hx : 0 ≤ x)
    {f : ℝ → ℝ} (h : Quad10Fit f) :
    |quad10Sum x a f - ∫ t in Ioc a 12, arc10W x t*f t| ≤ 1/10^40 := by
  have he := zoneQ_rule_bound (n := 16) ((quad10_int h hx).div_const (10^15))
    (fun _ hi => (quad10_panels ha hi).1)
    (fun _ hi => (quad10_hol h (quad10_panels ha hi).2 x).panel (quad10_panels ha hi).1.1)
  have hz : quad10Z a 0 = a := by simp [quad10Z]
  have hz' : quad10Z a 16 = 12 := by norm_num [quad10Z]
  rw [hz,hz',intervalIntegral.integral_of_le (by linarith only [ha.2]),integral_div] at he
  simp only [zoneQRule,← mul_div_assoc,← Finset.sum_div,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<10^15)] at he
  have ht : 2*(12-a)*zoneQPanelTol ≤ 1/10^55 := by
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha.1] : 2*(12-a)≤48)
      (by norm_num [zoneQPanelTol]))
    norm_num [zoneQPanelTol]
  exact ((div_le_iff₀ (by norm_num : (0:ℝ)<10^15)).mp (he.trans ht)).trans (by norm_num)

theorem quad10_error {f : ℝ → ℝ} (h : Quad10Fit f) {x : ℝ} (hx : 0 ≤ x)
    {a : ℝ} (ha : a ∈ Icc (-12:ℝ) 5) {S : Set ℝ} (hs : MeasurableSet S)
    (he : S ∩ Ioc (-12:ℝ) 12 = Ioc a 12) :
    |arc10I x S f-quad10Sum x a f| ≤ 1/10^18 := by
  apply (abs_sub_le _ (∫ t in Ioc a 12, arc10W x t*f t) _).trans
  have ht := quad10_sum_err ha hx h
  rw [abs_sub_comm] at ht
  exact (add_le_add (quad10_trim h hx hs he) ht).trans (by norm_num)

def Quad10Ray (a : ℝ) := if a = -12 then (univ : Set ℝ) else Ioi a

theorem quad10_ray {f : ℝ → ℝ} (h : Quad10Fit f) {x : ℝ} (hx : 0 ≤ x)
    {a : ℝ} (ha : a ∈ Icc (-12:ℝ) 5) :
    |arc10I x (Quad10Ray a) f-quad10Sum x a f| ≤ 1/10^18 := by
  unfold Quad10Ray
  split
  · rename_i he
    exact quad10_error h hx ha MeasurableSet.univ (by rw [he,univ_inter])
  apply quad10_error h hx ha measurableSet_Ioi
  ext u
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.1.trans_lt h.1,h.2⟩⟩

end Selection
