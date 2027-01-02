import Run18PhaseVertexEscape
import Orbit11Leading

/-! The last group vanishes and the leading mass has a right limit, including the case where the other two groups coalesce. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory
variable {r : ℕ}

def phasevertex18A (k l m : ℕ) (α h u : ℝ) :=
  orbit11A k l m u (orbit11Radius k l m α h u)

def phasevertex18B (k l m : ℕ) (α h u : ℝ) :=
  orbit11B k l m u (orbit11Radius k l m α h u)

def phasevertex18C (k l m : ℕ) (α h u : ℝ) :=
  orbit11C k l m u (orbit11Radius k l m α h u)

theorem phasevertex18_last (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ)) :
    Tendsto (phasevertex18C k l m α h) (𝓝[>] 0) (𝓝 0) := by
  have S : Orbit11Shape k l m (1/2) := ⟨hk,hm,by norm_num,by norm_num⟩
  have hd := phasevertex18_escape ha hk hm lo hi hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (S.limit_last.comp hd)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have T : Orbit11Shape k l m t := ⟨hk,hm,ht.1,ht.2⟩
    exact (T.ordered (T.scale ha lo hi).1).1.le
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have T : Orbit11Shape k l m t := ⟨hk,hm,ht.1,ht.2.trans S.bound⟩
  exact (orbit11_angle_last hk m hl ht.2 (T.scale ha lo hi).1).le

theorem phasevertex18_first (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ a, Tendsto (phasevertex18A k l m α h) (𝓝[>] 0) (𝓝 a) := by
  let f := phasevertex18A k l m α h
  let V := f '' Ioo (0:ℝ) 1
  have hv : V.Nonempty := (nonempty_Ioo.mpr zero_lt_one).image f
  have hb : BddBelow V := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    have S : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
    obtain ⟨hc,ht,hp⟩ := S.ordered (S.scale ha lo hi).1
    exact ((hc.trans ht).trans hp).le
  refine ⟨sInf V,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b h
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact h.trans_le (csInf_le hb ⟨t,ht,rfl⟩)
  intro b h
  obtain ⟨_,⟨u,hu,rfl⟩,hb'⟩ := exists_lt_of_csInf_lt hv h
  filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
  exact (orbit11_first_strict ha hk hl hm lo hi ⟨ht.1,ht.2.trans hu.2⟩ hu ht.2).trans hb'

end Selection
