import Upper17Stop

noncomputable section
open Set Real
namespace Selection

def upper17Hit (n : ℕ) (α h : ℝ) (r : ℕ × ℕ) (a b : ℝ) : Prop :=
  0 < r.2 ∧ 0 < orbit11Trim (upper16Error n r.1 r.2 α h) a b

/-- A positive inner length detects a split into two inhabited intervals. -/
def upper17Split (n : ℕ) (α h : ℝ) (r : ℕ × ℕ) (δ a : ℝ) :=
  orbit11Length fun b =>
    upper17Hit n α h r a b ∧ upper17Hit n α h r b (min 1 (a+δ))

def upper17Bad (n : ℕ) (α h δ : ℝ) : Prop :=
  ∃ r ∈ fill15UpperRows n h, 0 < orbit11Length (fun a => 0 < upper17Split n α h r δ a)

variable {n : ℕ} [NeZero n] {α h a b δ : ℝ} {r : ℕ × ℕ}

theorem upper17_hit (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : r ∈ fill15UpperRows n h) (h₀ : 0 ≤ a) (h₁ : b ≤ 1) :
    upper17Hit n α h r a b ↔ ∃ u ∈ upper17Wins n α h r, a < u ∧ u < b := by
  rcases r with ⟨k,l⟩
  have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
  have he : orbit11Trim (upper16Error n k l α h) a b =
      orbit11Depth true n k l (n-(k+l)) α h a b := by
    unfold upper16Error orbit11Depth orbit11Error
    rw [fill15_upper_value ha hh]
  unfold upper17Hit
  rw [he,S.has_winner ha h₀ h₁,←fill15_upper_value ha hh]
  constructor
  · rintro ⟨hl,u,hu,hw⟩
    exact ⟨u,⟨hl,orbit11_interior h₀ h₁ hu,hw⟩,hu⟩
  rintro ⟨u,⟨hl,_,hw⟩,hu⟩
  exact ⟨hl,u,hu,hw⟩

theorem upper17_split (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : r ∈ fill15UpperRows n h) (h₀ : a ∈ Ioo (0:ℝ) 1) (δ : ℝ) :
    0 < upper17Split n α h r δ a ↔
      ∃ u ∈ upper17Wins n α h r, ∃ v ∈ upper17Wins n α h r, a < u ∧ u < v ∧ v < a+δ := by
  let W := upper17Wins n α h r
  have he : ∀ b ∈ Ioo (0:ℝ) 1,
      (upper17Hit n α h r a b ∧ upper17Hit n α h r b (min 1 (a+δ))) ↔
        ∃ u ∈ W, ∃ v ∈ W, a < u ∧ v < a+δ ∧ b ∈ Ioo u v := by
    intro b hb
    rw [upper17_hit ha hh hr h₀.1.le hb.2.le,upper17_hit ha hh hr hb.1.le (min_le_left _ _)]
    constructor
    · rintro ⟨⟨u,hu,h₁,h₂⟩,v,hv,h₃,h₄⟩
      exact ⟨u,hu,v,hv,h₁,(lt_min_iff.mp h₄).2,h₂,h₃⟩
    rintro ⟨u,hu,v,hv,h₁,h₂,h₃,h₄⟩
    exact ⟨⟨u,hu,h₁,h₃⟩,v,hv,h₄,lt_min hv.2.1.2 h₂⟩
  unfold upper17Split
  rw [orbit11_length_congr he]
  have ho : IsOpen {b | b ∈ Ioo (0:ℝ) 1 ∧
      ∃ u ∈ W, ∃ v ∈ W, a < u ∧ v < a+δ ∧ b ∈ Ioo u v} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro b ⟨hb,u,hu,v,hv,h₁,h₂,h₃⟩
    exact ⟨Ioo 0 1 ∩ Ioo u v,fun _ h => ⟨h.1,u,hu,v,hv,h₁,h₂,h.2⟩,
      isOpen_Ioo.inter isOpen_Ioo,hb,h₃⟩
  rw [orbit11_length_open ho]
  constructor
  · rintro ⟨b,_,u,hu,v,hv,h₁,h₂,h₃,h₄⟩
    exact ⟨u,hu,v,hv,h₁,h₃.trans h₄,h₂⟩
  rintro ⟨u,hu,v,hv,h₁,h₂,h₃⟩
  obtain ⟨b,hb,hb'⟩ := exists_between h₂
  exact ⟨b,⟨hu.2.1.1.trans hb,hb'.trans hv.2.1.2⟩,u,hu,v,hv,h₁,h₃,hb,hb'⟩

end Selection