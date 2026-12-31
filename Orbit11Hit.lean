import Orbit11Trim

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F : ℝ → ℝ} {a b δ x : ℝ}

def orbit11Margin (a b x : ℝ) := min (x-a) (b-x)

theorem orbit11_interior (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Ioo a b) :
    x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩

theorem orbit11_margin (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Ioo a b) :
    orbit11Margin a b x ∈ Ioo (0:ℝ) 1 := by
  have h := orbit11_interior ha hb hx
  exact ⟨lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2),
    (min_le_left _ _).trans_lt ((sub_le_self x ha).trans_lt h.2)⟩

theorem orbit11_zero_of_gap (hc : ContinuousOn F (Ioo 0 1))
    (ha : 0 ≤ a) (hb : b ≤ 1) (hd : 0 < δ)
    (hg : ¬0 < orbit11Gap F (a+δ) (b-δ)) :
    ∃ x ∈ Ioo a b, F x = 0 ∧ δ ≤ orbit11Margin a b x := by
  have hs : Icc (a+δ) (b-δ) ⊆ Ioo a b := by
    rintro u ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  have hq : Icc (a+δ) (b-δ) ⊆ Ioo (0:ℝ) 1 :=
    fun _ hu => orbit11_interior ha hb (hs hu)
  have hne : (Icc (a+δ) (b-δ)).Nonempty := by
    obtain ⟨u,_,hu,_⟩ := (orbit11_gap hc).mp hg (1/2) (by norm_num)
    exact ⟨u,hu.1.le,hu.2.le⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn hne (hc.abs.mono hq)
  refine ⟨x,hs hx,?_,le_min (by linarith [hx.1]) (by linarith [hx.2])⟩
  by_contra hn
  have ht : min |F x| (1/2) ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_min (abs_pos.mpr hn) (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨u,_,hu,he⟩ := (orbit11_gap hc).mp hg _ ht
  exact (he.trans_le (min_le_left _ _)).not_le (isMinOn_iff.mp hm u ⟨hu.1.le,hu.2.le⟩)

theorem orbit11_gap_of_zero (hc : ContinuousOn F (Ioo 0 1))
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Ioo a b) (he : F x = 0)
    (hd : δ < orbit11Margin a b x) : ¬0 < orbit11Gap F (a+δ) (b-δ) := by
  unfold orbit11Margin at hd
  have h₁ := hd.trans_le (min_le_left _ _)
  have h₂ := hd.trans_le (min_le_right _ _)
  refine (orbit11_gap hc).mpr (fun t ht => ⟨x,orbit11_interior ha hb hx,
    ⟨by linarith,by linarith⟩,?_⟩)
  rw [he,abs_zero]
  exact ht.1

theorem orbit11_hit (hc : ContinuousOn F (Ioo 0 1))
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    0 < orbit11Trim F a b ↔ ∃ x ∈ Ioo a b, F x = 0 := by
  rw [orbit11_trim hc]
  constructor
  · rintro ⟨d,hd,hg⟩
    obtain ⟨x,hx,he,_⟩ := orbit11_zero_of_gap hc ha hb hd.1 hg
    exact ⟨x,hx,he⟩
  rintro ⟨x,hx,he⟩
  obtain ⟨d,hd,hd'⟩ := exists_between (orbit11_margin ha hb hx).1
  exact ⟨d,⟨hd,hd'.trans (orbit11_margin ha hb hx).2⟩,
    orbit11_gap_of_zero hc ha hb hx he hd'⟩

end Selection
