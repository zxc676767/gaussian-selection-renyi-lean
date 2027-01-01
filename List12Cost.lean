import List12Slot

/-! One fixed three-dimensional test suffices in addition to the
finite endpoint table. A strict depth test distinguishes attained
ties from limits on the boundary of the open arc. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n r k l m : ℕ} {α h u : ℝ} {p : Fin n → ℝ}

def List12Third (α h : ℝ) : Prop :=
  1/37 < α-1 ∧ α < triadOrder ∧ 0 < h ∧ binary10Edge α binary10C < h ∧
    h < log 3 ∧ 0 < orbit11Depth false 3 1 1 1 α h 0 1

open Classical in
def list12Cost (α h : ℝ) (r : ℕ) :=
  if r = 3 ∧ List12Third α h then orbit11Answer false 3 α h
  else list12Endpoints α h r

theorem List12Third.strip (ht : List12Third α h) :
    Orbit11Strip false 3 1 1 1 h := by
  obtain ⟨_,_,hh,_,hu,_⟩ := ht
  norm_num [Orbit11Strip,Orbit11Row,hh,hu]

theorem List12Slot.realize_cost (S : List12Slot n h r) (ha : 1 < α) :
    ∃ k l m, Orbit11Strip false n k l m h ∧
      ∃ u ∈ Ioo (0:ℝ) 1, k+l+m = r ∧ list12Cost α h r = orbit11Track k l m α h u := by
  unfold list12Cost
  split
  next ht =>
    rcases ht with ⟨rfl,h3⟩
    obtain ⟨hu,he⟩ := h3.strip.extract ha le_rfl le_rfl h3.2.2.2.2.2
    exact ⟨1,1,1,h3.strip.change S.2.1,_,hu,rfl,he.symm⟩
  obtain ⟨k,m,T,he,hw⟩ := S.realize α
  exact ⟨k,0,m,T,1/2,by norm_num,he,hw⟩

theorem List12Slot.le_endpoints (S : List12Slot n h r) (ha : 1 < α) :
    list12Cost α h r ≤ list12Endpoints α h r := by
  unfold list12Cost
  split
  next ht =>
    rcases ht with ⟨rfl,_⟩
    obtain ⟨k,m,T,he,hw⟩ := S.realize α
    rw [hw]
    exact orbit11_min_benchmark (n := 3) (h := h) ha k m (T.change he.le)
  exact le_rfl

variable [NeZero n]

theorem List12Slot.bound (S : List12Slot n h r) (ha : 1 < α) :
    orbit11Answer false n α h ≤ list12Cost α h r := by
  obtain ⟨_,_,_,T,_,hu,_,hw⟩ := S.realize_cost ha
  obtain ⟨hp,he,hv⟩ := T.feasible ha hu
  exact (orbit11_min_bound ha hp he).trans_eq (hv.trans hw.symm)

theorem Orbit11Strip.third12 (S : Orbit11Strip false n k l m h)
    (ha : 1 < α) (hl : 0 < l) (hu : u ∈ Ioo (0:ℝ) 1)
    (hw : orbit11Track k l m α h u = orbit11Answer false n α h) :
    k = 1 ∧ l = 1 ∧ m = 1 ∧ List12Third α h ∧
    orbit11Answer false 3 α h = orbit11Answer false n α h := by
  let q := orbit11Point α h u S.1
  obtain ⟨hp,he,hv⟩ := S.feasible ha hu
  have hm := (orbit11_min_test ha hp he).mpr (hv.trans hw)
  have hloc : IsLocalMinOn gaussianWidth (full10Face α h q) q := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact isMinOn_iff.mp hm t ⟨ht.1,ht.2.1⟩
  have h3 : 2 < (positiveMasses q).card := by
    change 2 < (positiveMasses (orbit11Point α h u S.1)).card
    rw [(S.pattern ha hu).three hl]
    decide
  have hn : ¬(3 < (positiveSupport q).card ∨ α-1 ≤ 1/37 ∨ triadOrder ≤ α ∨
      h ≤ binary10Edge α binary10C ∨ log 3 ≤ h) :=
    fun hr => h3.not_le (list12_levels ha hp he hloc hr)
  push_neg at hn
  obtain ⟨hs,hb,ht,hlo,hhi⟩ := hn
  have hsum : k+l+m ≤ 3 := (S.size ha hu).symm.trans_le hs
  have hk := S.2.1
  rcases S.2.2 with ⟨_,hl0,_⟩|⟨hm',hh,_⟩
  · exact (hl.ne' hl0).elim
  have hk' : k = 1 := by omega
  have hl' : l = 1 := by omega
  have hm'' : m = 1 := by omega
  subst k l m
  have hh' : 0 < h := by simpa using hh
  have hv' := S.min_transfer (d := 3) ha le_rfl S.1 hu hw
  have hd := ((S.change (d := 3) le_rfl).has_winner ha le_rfl le_rfl).mpr ⟨u,hu,hv'⟩
  exact ⟨rfl,rfl,rfl,⟨hb,ht,hh',hlo,hhi,hd⟩,hv'.symm.trans hw⟩

end Selection
