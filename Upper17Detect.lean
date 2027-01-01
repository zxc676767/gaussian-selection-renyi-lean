import Upper17Split

noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {α h δ : ℝ} {r : ℕ × ℕ}

theorem upper17_detect (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : r ∈ fill15UpperRows n h) (δ : ℝ) :
    0 < orbit11Length (fun a => 0 < upper17Split n α h r δ a) ↔
      ∃ u ∈ upper17Wins n α h r, ∃ v ∈ upper17Wins n α h r,
        u < v ∧ v-u < δ := by
  let W := upper17Wins n α h r
  have he (a : ℝ) (ha' : a ∈ Ioo (0:ℝ) 1) :
      0 < upper17Split n α h r δ a ↔
        ∃ u ∈ W, ∃ v ∈ W, u < v ∧ a ∈ Ioo (v-δ) u := by
    rw [upper17_split ha hh hr ha']
    constructor
    · rintro ⟨u,hu,v,hv,h₁,h₂,h₃⟩
      exact ⟨u,hu,v,hv,h₂,by linarith only [h₃],h₁⟩
    rintro ⟨u,hu,v,hv,h₁,h₂,h₃⟩
    exact ⟨u,hu,v,hv,h₃,h₁,by linarith only [h₂]⟩
  have ho : IsOpen {a | a ∈ Ioo (0:ℝ) 1 ∧
      ∃ u ∈ W, ∃ v ∈ W, u < v ∧ a ∈ Ioo (v-δ) u} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro a ⟨ha',u,hu,v,hv,h₁,h₂⟩
    exact ⟨Ioo 0 1 ∩ Ioo (v-δ) u,fun _ h => ⟨h.1,u,hu,v,hv,h₁,h.2⟩,
      isOpen_Ioo.inter isOpen_Ioo,ha',h₂⟩
  rw [orbit11_length_congr he,orbit11_length_open ho]
  constructor
  · rintro ⟨a,_,u,hu,v,hv,h₁,h₂,h₃⟩
    exact ⟨u,hu,v,hv,h₁,by linarith only [h₂,h₃]⟩
  rintro ⟨u,hu,v,hv,h₁,h₂⟩
  have hm : max 0 (v-δ) < u := max_lt hu.2.1.1 (by linarith only [h₂])
  obtain ⟨a,ha',ha''⟩ := exists_between hm
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp ha'
  exact ⟨a,⟨h₃,ha''.trans hu.2.1.2⟩,u,hu,v,hv,h₁,h₄,ha''⟩

theorem upper17_good (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    ¬upper17Bad n α h δ ↔ Upper17Apart n α h δ := by
  constructor
  · intro hn r hr u hu v hv he
    by_contra! h
    apply hn
    refine ⟨r,hr,(upper17_detect ha hh hr δ).mpr ?_⟩
    rcases lt_or_gt_of_ne he with h'|h'
    · rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr h')] at h
      exact ⟨u,hu,v,hv,h',h⟩
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h')] at h
    exact ⟨v,hv,u,hu,h',h⟩
  rintro hs ⟨r,hr,he⟩
  obtain ⟨u,hu,v,hv,h₁,h₂⟩ := (upper17_detect ha hh hr δ).mp he
  have he' := hs r hr v hv u hu h₁.ne'
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h₁)] at he'
  exact h₂.not_le he'

end Selection