import Orbit12Band
import Orbit12Force
import Orbit12Order

/-! A finite list of integral tests for all orders. The weak version
detects isolated contacts as well as ordinary crossings. No finite
partition, derivative test or regular-value assumption is used. -/
noncomputable section
open Real Set
namespace Selection

variable {n k : ℕ} [NeZero n] {α x y : ℝ}

def Orbit12Pair (strict : Bool) (n : ℕ) (α x y : ℝ) :=
  if strict then ∀ r s, List12Win n α x r → List12Win n α y s → s < r
  else ∃ r s, List12Win n α x r ∧ List12Win n α y s ∧ s < r

theorem orbit12_pair_iff (strict : Bool) (ha : 1 < α) (hx : x ∈ Icc 0 (log n))
    (hy : y ∈ Icc 0 (log n)) (hxy : x < y) :
    Orbit12Pair strict n α x y ↔
      ∃ k : ℕ, 2 ≤ k ∧ k < n ∧ orbit11Answer false n α y ≤ orbit11UniformWidth k ∧
        Orbit12Rel strict α (orbit12Cut n k (orbit11Answer false n α x)) ∧
        Orbit12Rel strict (orbit12Cut n k (orbit11Answer false n α y)) α := by
  cases strict
  · exact orbit12_reverse_iff ha hx hy hxy
  exact orbit12_forced_iff ha hx hy hxy

def orbit12Diagram (n k : ℕ) [NeZero n] [NeZero k] (w : ℝ) :=
  1 + orbit12Quadrature n k w (7/17)

theorem orbit12_diagram [NeZero k] (hn : k ≤ n) :
    EqOn (orbit12Diagram n k) (orbit12Cut n k) (Icc 0 (orbit11UniformWidth k)) := by
  intro w hw
  rw [orbit12Diagram,orbit12_quadrature hn hw le_rfl]
  ring

theorem orbit12_diagram_band [NeZero k] (strict : Bool) (α : ℝ) (hn : k ≤ n) :
    0 < orbit12Band strict (orbit12Diagram n k) (orbit11UniformWidth k) α ↔
      ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ orbit11UniformWidth k ∧
        Orbit12Rel strict α (orbit12Cut n k u) ∧ Orbit12Rel strict (orbit12Cut n k v) α := by
  have hk := NeZero.pos k
  have he := orbit12_diagram hn
  have hc := (orbit12_cut_continuous hk hn).congr he
  have hb (w) (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
      orbit12Diagram n k w ∈ Icc (-2) 2 := by
    rw [he hw]
    have h := orbit12_cut_bounds hk hn hw.2
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  rw [orbit12_band strict _ _ α hc hb]
  constructor
  · rintro ⟨u,v,hu,huv,hv,h1,h2⟩
    rw [he (show u ∈ Icc 0 (orbit11UniformWidth k) from ⟨hu,huv.le.trans hv⟩)] at h1
    rw [he (show v ∈ Icc 0 (orbit11UniformWidth k) from ⟨hu.trans huv.le,hv⟩)] at h2
    exact ⟨u,v,hu,huv,hv,h1,h2⟩
  rintro ⟨u,v,hu,huv,hv,h1,h2⟩
  refine ⟨u,v,hu,huv,hv,?_,?_⟩
  · rw [he (show u ∈ Icc 0 (orbit11UniformWidth k) from ⟨hu,huv.le.trans hv⟩)]
    exact h1
  rw [he (show v ∈ Icc 0 (orbit11UniformWidth k) from ⟨hu.trans huv.le,hv⟩)]
  exact h2

/-- Put strict=false for ordinary reversals and strict=true for forced
reversals. There is one test for each integer j+2 in [2,n-1]. -/
theorem orbit12_reversal (strict : Bool) (ha : 1 < α) :
    (∃ x ∈ Icc 0 (log n), ∃ y ∈ Icc 0 (log n), x < y ∧ Orbit12Pair strict n α x y) ↔
      ∃ j : ℕ, j+2 < n ∧
        0 < orbit12Band strict (orbit12Diagram n (j+2)) (orbit11UniformWidth (j+2)) α := by
  constructor
  · rintro ⟨x,hx,y,hy,hxy,hp⟩
    obtain ⟨k,hk,hn,hw,h1,h2⟩ := (orbit12_pair_iff strict ha hx hy hxy).mp hp
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    exact ⟨j,hn,(orbit12_diagram_band strict α hn.le).mpr ⟨_,_,
      (orbit12_maps false ha hx).1,orbit12_order n false ha hx hy hxy,hw,h1,h2⟩⟩
  rintro ⟨j,hn,h⟩
  obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := (orbit12_diagram_band strict α hn.le).mp h
  have hk : 0 < j+2 := by omega
  have hu' := orbit12_width_bound hk hn.le (show u ∈ Icc 0 (orbit11UniformWidth (j+2))
    from ⟨hu,huv.le.trans hv⟩)
  have hv' := orbit12_width_bound hk hn.le (show v ∈ Icc 0 (orbit11UniformWidth (j+2))
    from ⟨hu.trans huv.le,hv⟩)
  obtain ⟨hx,hx'⟩ := orbit12_right false ha hu'
  obtain ⟨hy,hy'⟩ := orbit12_right false ha hv'
  have hxy := orbit12_inverse_order n false ha hu' hv' huv
  refine ⟨_,hx,_,hy,hxy,(orbit12_pair_iff strict ha hx hy hxy).mpr ?_⟩
  rw [hx',hy']
  exact ⟨j+2,by omega,hn,hv,h1,h2⟩

end Selection
