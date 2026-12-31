import Orbit11Band
import Orbit11Strip

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n j k l m : ℕ} {vertex : Bool} {x y a b α h : ℝ}

theorem Orbit11Band.compare (B : Orbit11Band n j vertex) (hx : x ∈ Ioo (0:ℝ) 1) (hk : 0 < k) :
    (log k ≤ orbit11BandLevel j vertex x ↔ k ≤ j) ∧
    (log k < orbit11BandLevel j vertex x ↔ k < j ∨ k = j ∧ vertex = false) := by
  have hp := zero_lt_one.trans (B.bounds hx).1
  have hq : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [orbit11BandLevel,log_le_log_iff hq hp,log_lt_log_iff hq hp]
  exact orbit11_span_nat j k vertex hx

theorem Orbit11Band.stable (B : Orbit11Band n j vertex) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1)
    (S : Orbit11Strip false n k 0 m (orbit11BandLevel j vertex x)) :
    Orbit11Strip false n k 0 m (orbit11BandLevel j vertex y) := by
  have h₁ := B.compare hx S.2.1
  have h₂ := B.compare hy S.2.1
  refine ⟨S.1,S.2.1,?_⟩
  rcases S.2.2 with ⟨hm,_,he⟩|⟨hm,lo,hi,hr⟩
  · refine Or.inl ⟨hm,rfl,le_antisymm (le_of_not_gt ?_)
      (h₂.1.mpr (h₁.1.mp he.ge))⟩
    exact fun h => (h₁.2.mpr (h₂.2.mp h)).ne he.symm
  refine Or.inr ⟨hm,h₂.2.mpr (h₁.2.mp lo),?_,hr⟩
  simp only [Nat.cast_zero,add_zero,← Nat.cast_add] at hi ⊢
  have hkm : 0 < k+m := S.2.1.trans_le (Nat.le_add_right k m)
  exact lt_of_not_ge fun h => hi.not_le ((B.compare hx hkm).1.mpr ((B.compare hy hkm).1.mp h))

/-- A continuous parametrization of the closed order interval.
Both boundary orders are attained inside the unit interval. -/
def orbit11Between (a b x : ℝ) := max a (min b (a+(3*x-1)*(b-a)))

theorem orbit11_between (hab : a ≤ b) (x : ℝ) :
    orbit11Between a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem orbit11_between_cover (ha : a ≤ α) (hb : α ≤ b) :
    ∃ x ∈ Ioo (0:ℝ) 1, orbit11Between a b x = α := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · have he := le_antisymm ha (hb.trans_eq h.symm)
    exact ⟨1/2,by norm_num,by rw [← he,← h]; simp [orbit11Between]⟩
  have hd := sub_pos.mpr h
  let t := (α-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hs : t ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hb a)
  refine ⟨(1+t)/3,⟨by linarith,by linarith⟩,?_⟩
  have he : t*(b-a) = α-a := div_mul_cancel₀ _ hd.ne'
  rw [orbit11Between,show 3*((1+t)/3)-1 = t by ring,he,
    show a+(α-a) = α by ring,min_eq_right hb,max_eq_right ha]

def orbit11ParA (a b : ℝ) (q : Orbit11Cube) := orbit11Between a b q.1
def orbit11ParH (j : ℕ) (vertex : Bool) (q : Orbit11Cube) := orbit11BandLevel j vertex q.2.1
def orbit11ParU (q : Orbit11Cube) := q.2.2

theorem orbit11_box_coords {q : Orbit11Cube} :
    q ∈ orbit11Box 0 ↔
      q.1 ∈ Ioo (0:ℝ) 1 ∧ q.2.1 ∈ Ioo (0:ℝ) 1 ∧ q.2.2 ∈ Ioo (0:ℝ) 1 := by
  simp only [orbit11Box,sub_zero,mem_prod]

theorem orbit11_parA (a b : ℝ) : Continuous (orbit11ParA a b) := by
  unfold orbit11ParA orbit11Between
  fun_prop

theorem orbit11_parH (B : Orbit11Band n j vertex) :
    ContinuousOn (orbit11ParH j vertex) (orbit11Box 0) := by
  have hc : Continuous (fun q : Orbit11Cube => orbit11Span j vertex q.2.1) := by
    cases vertex <;> simp only [orbit11Span,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  exact hc.continuousOn.log
    (fun _ hq => (zero_lt_one.trans (B.bounds (orbit11_box_coords.mp hq).2.1).1).ne')

end Selection
