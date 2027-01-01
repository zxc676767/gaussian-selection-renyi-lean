import Run18AnchorGlobal

/-! All possible heights at the lower end of an inversion, with
a sentinel above every actual cut. No infimum needs to be attained. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def valley18Values (n : ℕ) : Set ℝ :=
  insert 2 {a | ∃ k, 2 ≤ k ∧ k ≤ n ∧ ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ orbit11UniformWidth k ∧
    a = orbit12Cut (n+1) k y ∧ a ≤ orbit12Cut (n+1) k x}

variable {n : ℕ} {c : ℝ}

theorem valley18_lower : ∀ a ∈ valley18Values n, 1 ≤ a := by
  rintro a (rfl|⟨k,hk,hd,x,y,_,_,hy,rfl,_⟩)
  · norm_num
  exact (orbit12_cut_bounds (by omega : 0 < k) (hd.trans (Nat.le_succ n)) hy).1

theorem valley18_bounds (n : ℕ) :
    1 ≤ sInf (valley18Values n) ∧ sInf (valley18Values n) ≤ 2 := by
  have h₂ : (2:ℝ) ∈ valley18Values n := Or.inl rfl
  exact ⟨le_csInf ⟨2,h₂⟩ valley18_lower,csInf_le ⟨1,valley18_lower⟩ h₂⟩

theorem valley18_iff (hc : c ≤ 2) :
    c ≤ sInf (valley18Values n) ↔
    ∀ k, 2 ≤ k → k ≤ n → ∀ u v, 0 ≤ u → u < v → v ≤ orbit11UniformWidth k →
      orbit12Cut (n+1) k v < c → orbit12Cut (n+1) k u < orbit12Cut (n+1) k v := by
  have hb : BddBelow (valley18Values n) := ⟨1,valley18_lower⟩
  constructor
  · intro h k hk hd u v hu huv hv ht
    exact lt_of_not_ge fun hl => ht.not_le (h.trans (csInf_le hb
      (Or.inr ⟨k,hk,hd,u,v,hu,huv,hv,rfl,hl⟩)))
  intro h
  apply le_csInf (show (valley18Values n).Nonempty from ⟨2,Or.inl rfl⟩)
  rintro a (rfl|⟨k,hk,hd,x,y,hx,hxy,hy,rfl,hl⟩)
  · exact hc
  exact le_of_not_gt fun ht => (h k hk hd x y hx hxy hy ht).not_le hl

end Selection
