import Orbit11Block

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Finset
namespace Orbit11Block
variable {n k l m : ℕ} {x y z : ℝ} (B : Orbit11Block n k l m)

/-- Standard representative on consecutive labels. -/
def canon (hn : k+l+m ≤ n) : Orbit11Block n k l m where
  first := initialLabels n k
  second := initialLabels n (k+l) \ initialLabels n k
  third := initialLabels n (k+l+m) \ initialLabels n (k+l)
  ab := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  ac := Finset.disjoint_left.mpr (fun _ ha hc => (Finset.mem_sdiff.mp hc).2
    (mem_initialLabels.mpr ((mem_initialLabels.mp ha).trans_le (Nat.le_add_right k l))))
  bc := Finset.disjoint_left.mpr (fun _ hb hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mp hb).1)
  cardA := card_initialLabels (by omega)
  cardB := by
    have h : initialLabels n k ⊆ initialLabels n (k+l) :=
      fun _ hi => mem_initialLabels.mpr ((mem_initialLabels.mp hi).trans_le (Nat.le_add_right _ _))
    rw [card_sdiff h,card_initialLabels (show k+l ≤ n by omega),card_initialLabels (by omega)]
    omega
  cardC := by
    have h : initialLabels n (k+l) ⊆ initialLabels n (k+l+m) :=
      fun _ hi => mem_initialLabels.mpr ((mem_initialLabels.mp hi).trans_le (Nat.le_add_right _ _))
    rw [card_sdiff h,card_initialLabels hn,card_initialLabels (by omega)]
    omega

theorem canon_eval (hn : k+l+m ≤ n) (i : Fin n) :
    (canon hn).vector x y z i =
      if i.val < k then x else if i.val < k+l then y else if i.val < k+l+m then z else 0 := by
  simp only [vector,canon,Finset.mem_sdiff,mem_initialLabels]
  split_ifs <;> first | rfl | omega

theorem canon_antitone (hn : k+l+m ≤ n) (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    Antitone ((canon hn).vector x y z) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  rw [canon_eval,canon_eval]
  split_ifs <;> first | omega | linarith

theorem class_count (hz : 0 < z) (hy : z < y) (hx : y < x) (t : ℝ) :
    (massClass (B.vector x y z) t).card =
      if t = x then k else if t = y then l else if t = z then m else
        if t = 0 then n - (k+l+m) else 0 := by
  have hy' := hz.trans hy
  have hx' := hy'.trans hx
  have hzx := hy.trans hx
  split
  next h =>
    subst t
    have h : massClass (B.vector x y z) x = B.first := by
      ext i
      rw [mem_massClass]
      by_cases hi : i ∈ B.first
      · simp [B.vecA hi,hi]
      unfold vector
      split_ifs <;> simp [hi,hx.ne,hzx.ne,hx'.ne]
    rw [h,B.cardA]
  next ht =>
    split
    next h =>
      subst t
      have h : massClass (B.vector x y z) y = B.second := by
        ext i
        rw [mem_massClass]
        by_cases hi : i ∈ B.second
        · simp [B.vecB hi,hi]
        unfold vector
        split_ifs <;> simp [hi,hx.ne',hy.ne,hy'.ne]
      rw [h,B.cardB]
    next hu =>
      split
      next h =>
        subst t
        have h : massClass (B.vector x y z) z = B.third := by
          ext i
          rw [mem_massClass]
          by_cases hi : i ∈ B.third
          · simp [B.vecC hi,hi]
          unfold vector
          split_ifs <;> simp [hi,hzx.ne',hy.ne',hz.ne]
        rw [h,B.cardC]
      next hv =>
        split
        next h =>
          subst t
          have h : massClass (B.vector x y z) 0 = B.supportᶜ := by
            ext i
            rw [mem_massClass,Finset.mem_compl]
            by_cases hi : i ∈ B.support
            · have hpos := mem_positiveSupport.mp ((show
                  i ∈ positiveSupport (B.vector x y z) by rwa [B.supported hx' hy' hz]))
              simp [hi,hpos.ne']
            simp [B.vecZero hi,hi]
          rw [h,card_compl,Fintype.card_fin,B.size]
        next hw =>
          apply card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro i
          rw [mem_massClass]
          unfold vector
          split_ifs <;> first | exact Ne.symm ht | exact Ne.symm hu | exact Ne.symm hv | exact Ne.symm hw

theorem perm (B' : Orbit11Block n k l m) (hz : 0 < z) (hy : z < y) (hx : y < x) :
    ∃ σ : Equiv.Perm (Fin n), B.vector x y z = B'.vector x y z ∘ σ := by
  let e (t : ℝ) : {i // B.vector x y z i = t} ≃ {i // B'.vector x y z i = t} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact (B.class_count hz hy hx t).trans (B'.class_count hz hy hx t).symm)
  exact ⟨Equiv.ofFiberEquiv e,funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end Orbit11Block

end Selection
