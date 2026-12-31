import Orbit11Box

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n j k m : ℕ} {vertex : Bool} {x y h : ℝ}

def Orbit11Band (n j : ℕ) (vertex : Bool) : Prop :=
  0 < j ∧ j < n ∧ (vertex = true → 1 < j)

def orbit11Span (j : ℕ) (vertex : Bool) (x : ℝ) :=
  (j:ℝ) + if vertex then 0 else x

def orbit11BandLevel (j : ℕ) (vertex : Bool) (x : ℝ) :=
  log (orbit11Span j vertex x)

theorem orbit11_span_bounds (j : ℕ) (vertex : Bool) (hx : x ∈ Ioo (0:ℝ) 1) :
    (j:ℝ) ≤ orbit11Span j vertex x ∧ orbit11Span j vertex x < (j:ℝ)+1 := by
  cases vertex <;> simp [orbit11Span,hx.1.le,hx.2]

theorem orbit11_span_nat (j k : ℕ) (vertex : Bool) (hx : x ∈ Ioo (0:ℝ) 1) :
    ((k:ℝ) ≤ orbit11Span j vertex x ↔ k ≤ j) ∧
    ((k:ℝ) < orbit11Span j vertex x ↔ k < j ∨ (k = j ∧ vertex = false)) := by
  obtain ⟨hl,hu⟩ := orbit11_span_bounds j vertex hx
  have hv : orbit11Span j vertex x < ((j+1:ℕ):ℝ) := by simpa using hu
  constructor
  · constructor
    · intro h
      exact Nat.le_of_lt_succ (Nat.cast_lt.mp (h.trans_lt hv))
    exact fun h => (Nat.cast_le.mpr h).trans hl
  constructor
  · intro h
    have he := Nat.le_of_lt_succ (Nat.cast_lt.mp (h.trans hv))
    rcases he.eq_or_lt with he|he
    · subst k
      cases vertex
      · exact Or.inr ⟨rfl,rfl⟩
      simp [orbit11Span] at h
    exact Or.inl he
  rintro (h|⟨rfl,rfl⟩)
  · exact (Nat.cast_lt.mpr h).trans_le hl
  simp [orbit11Span,hx.1]

theorem Orbit11Band.bounds (B : Orbit11Band n j vertex) (hx : x ∈ Ioo (0:ℝ) 1) :
    1 < orbit11Span j vertex x ∧ orbit11Span j vertex x < (n:ℝ) := by
  have h : 1 ≤ j := B.1
  have hl : (1:ℝ) < orbit11Span j vertex x := by
    have ht : 1 < j ∨ 1 = j ∧ vertex = false := by
      rcases h.eq_or_lt with H|H
      · refine Or.inr ⟨H,?_⟩
        cases vertex
        · rfl
        exact ((B.2.2 rfl).ne H).elim
      exact Or.inl H
    simpa using (orbit11_span_nat j 1 vertex hx).2.mpr ht
  have hu := mt (orbit11_span_nat j n vertex hx).1.mp B.2.1.not_le
  exact ⟨hl,lt_of_not_ge hu⟩

theorem Orbit11Band.level (B : Orbit11Band n j vertex) (hx : x ∈ Ioo (0:ℝ) 1) :
    orbit11BandLevel j vertex x ∈ Ioo 0 (log n) :=
  ⟨log_pos (B.bounds hx).1,log_lt_log (zero_lt_one.trans (B.bounds hx).1) (B.bounds hx).2⟩

theorem orbit11_band_cover (hh : h ∈ Ioo 0 (log n)) :
    ∃ j vertex, Orbit11Band n j vertex ∧
      ∃ y ∈ Ioo (0:ℝ) 1, orbit11BandLevel j vertex y = h := by
  have hn : 0 < n := by
    by_contra hn
    have h := hh.1.trans hh.2
    simp [Nat.eq_zero_of_not_pos hn] at h
  have h₁ : 1 < exp h := one_lt_exp_iff.mpr hh.1
  have h₂ : exp h < n := (exp_lt_exp.mpr hh.2).trans_eq (exp_log (Nat.cast_pos.mpr hn))
  let j := ⌊exp h⌋₊
  have hj : 0 < j := Nat.floor_pos.mpr h₁.le
  have h₃ : (j:ℝ) ≤ exp h := Nat.floor_le (exp_pos h).le
  have h₄ : j < n := Nat.cast_lt.mp (h₃.trans_lt h₂)
  rcases h₃.eq_or_lt with he|he
  · have ht : (1:ℝ) < j := h₁.trans_eq he.symm
    refine ⟨j,true,⟨hj,h₄,fun _ => by exact_mod_cast ht⟩,1/2,by norm_num,?_⟩
    simp [orbit11BandLevel,orbit11Span,he]
  refine ⟨j,false,⟨hj,h₄,by simp⟩,exp h-j,⟨sub_pos.mpr he,?_⟩,?_⟩
  · have ht : exp h < (j:ℝ)+1 := Nat.lt_floor_add_one (exp h)
    linarith
  rw [orbit11BandLevel,orbit11Span,if_neg (by decide : false ≠ true),
    show (j:ℝ)+(exp h-j) = exp h by ring,log_exp]

end Selection
