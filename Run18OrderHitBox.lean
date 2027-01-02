import Run18OrderHitSquare

/-! One parameter and one transition time provide a whole rectangle, including when the order is an endpoint of the prescribed interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

theorem orderhit18_box (hb : 0 < b) (hb' : b ∈ Icc a c)
    (he : OrderHit18Transition n E b) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ orderhit18Region n E a c := by
  obtain ⟨h,⟨hh,hne⟩,hE⟩ := he
  obtain ⟨d,hd,hv⟩ := ordersides18_result hb hh
  have ha := lt_add_of_pos_right 1 hb
  have hp (t : Bool) : twinjump18J t n (1+b) h ∈ Icc 2 n :=
    ⟨(twinjump18_index ha hh t).1,(twinjump18_index ha hh t).2.1⟩
  have hz : (twinjump18J false n (1+b) h,twinjump18J true n (1+b) h)
      ∈ orderhit18Pairs n E := ⟨hE,hne,hp false,hp true⟩
  refine ⟨Ioo (h-d) (h-d/2) ×ˢ Ioo (h+d/2) (h+d),isOpen_Ioo.prod isOpen_Ioo,
    (nonempty_Ioo.mpr (by linarith)).prod (nonempty_Ioo.mpr (by linarith)),?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨hx',hxy,hy',hw,hl,hr⟩ := hv x hx y hy
  refine orderhit18_mem.mpr ⟨hx',hxy,hy',_,hz,h,Ioo_subset_Icc_self hh,b,hb',?_⟩
  simp only [orderhit18W,hw,hl,hr,add_zero,le_refl]

end Selection
