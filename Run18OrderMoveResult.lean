import Run18OrderMoveMove
import Run18TailFlatOrbit

/-! The binary pattern propagates to higher orders and the full one-leader pattern to lower orders at the entropy of the same law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordmove18_binary [NeZero n] {p : Fin (n+1) → ℝ}
    (hu : 0 < u) (hv : 0 < v) (hs : v < u) (hh : h ∈ Ioo 0 (log 2))
    (hp : Law p) (he : entropy (1+u) p = h) (H : TwoPattern p 1 1)
    (hc : tailflat18Class n (1+v) (entropy (1+v) p) 1) :
    tailflat18Class n (1+u) h 1 := by
  have ho := (hc.1 p).mpr ⟨hp,rfl,H⟩
  apply tailflat18_class (lt_add_of_pos_right _ hu) hh Nat.one_pos
  intro q hq
  obtain ⟨l,hl,_,K⟩ := ordmove18_pattern hu hh hq
  have ht := (ordmove18_order hu hv he ho hq Nat.one_pos hl H K).1 hs
  have h1 : l = 1 := by omega
  exact h1 ▸ K

theorem ordmove18_full [NeZero n] {p : Fin (n+1) → ℝ}
    (hu : 0 < u) (hs : u < v) (hh : h ∈ Ioo 0 (log 2))
    (hp : Law p) (he : entropy (1+u) p = h) (H : TwoPattern p 1 n)
    (hc : tailflat18Class n (1+v) (entropy (1+v) p) n) :
    tailflat18Class n (1+u) h n := by
  have ho := (hc.1 p).mpr ⟨hp,rfl,H⟩
  apply tailflat18_class (lt_add_of_pos_right _ hu) hh (NeZero.pos _)
  intro q hq
  obtain ⟨l,hl,hln,K⟩ := ordmove18_pattern hu hh hq
  have ht := (ordmove18_order hu (hu.trans hs) he ho hq (NeZero.pos n) hl H K).2 hs
  rw [le_antisymm hln ht] at K
  exact K

end Selection
