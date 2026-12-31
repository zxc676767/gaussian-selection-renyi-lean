import Triad11Rules

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y L R a : ℝ} {f d e g : ℝ → ℝ}

def Triad11Tilt (x y L R : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ c k : ℝ, k ∈ Ioo (0:ℝ) 1 ∧ -x < c-k*x ∧ c+k*y < y ∧ triad11Bent x y L R g c k

theorem triad11_shift (hx : 0 < x) (hy : 0 < y)
    (hb : Triad11Tilt x y L R f) (ha : a ∈ Icc (-x) y)
    {F : ℝ → ℝ → ℝ} {scale : ℝ → ℝ}
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, 0 < scale t)
    (hP : ∀ z ∈ Ioo (-x) y, F z 0 = 0 ∧ F z 1 = f z ∧ ContinuousOn (F z) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (F z) (scale t * g (triad11Along a t z)) t) :
    Triad11Tilt x y L R g := by
  obtain ⟨c,k,hk,hl,hr,h⟩ := hb
  have hlc := sub_lt_self c (mul_pos hk.1 hx)
  have hrc := lt_add_of_pos_right c (mul_pos hk.1 hy)
  have hc : c ∈ Ioo (-x) y := ⟨hl.trans hlc,hrc.trans hr⟩
  have h1 : c-k*x ∈ Ioo (-x) y := ⟨hl,hlc.trans hc.2⟩
  have h2 : c+k*y ∈ Ioo (-x) y := ⟨hc.1.trans hrc,hr⟩
  obtain ⟨t,ht,hm⟩ := triad11_lift h hc h1 h2 hs hP
  refine ⟨_,_,⟨mul_pos ht.1 hk.1,(mul_lt_of_lt_one_left hk.1 ht.2).trans hk.2⟩,?_,?_,hm⟩
  · have hp := (triad11_interior ha h1 ht).1
    unfold triad11Along at hp ⊢
    linarith only [hp]
  have hp := (triad11_interior ha h2 ht).2
  unfold triad11Along at hp ⊢
  linarith only [hp]

theorem triad11_moveA (hx : 0 < x) (hy : 0 < y) (hf : f (-x) = 0)
    (hd : ∀ z ∈ Icc (-x) y, HasDerivAt f (d z) z)
    (he : ∀ z ∈ Icc (-x) y, HasDerivAt d (e z) z)
    (hg : ∀ z ∈ Icc (-x) y, HasDerivAt e (g z) z)
    (hb : Triad11Tilt x y L R (triad11D2 (-x) f d e)) :
    Triad11Tilt x y L R g := by
  have ha := left_mem_Icc.mpr ((neg_neg_of_pos hx).trans hy).le
  apply triad11_shift hx hy hb ha (F := triad11A (-x) f d e) (scale := fun t => t^2)
    (fun t ht => pow_pos ht.1 2)
  intro z hz
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    triad11_along ha (Ioo_subset_Icc_self hz) ht
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    triad11_A_rule (t := t) hz.1.ne' (hd _ (h t ht)) (he _ (h t ht)) (hg _ (h t ht))
  refine ⟨(triad11_A_law (d:=d) (e:=e) z hf).1,(triad11_A_law (d:=d) (e:=e) z hf).2,?_,?_⟩
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  exact fun t ht => hD t (Ioo_subset_Icc_self ht)

theorem triad11_moveB (hx : 0 < x) (hy : 0 < y) (hf : f y = 0)
    (hd : ∀ z ∈ Ioc (-x) y, HasDerivAt f (d z) z)
    (he : ∀ z ∈ Ioc (-x) y, HasDerivAt d (e z) z)
    (hb : Triad11Tilt x y L R (triad11D y f d)) :
    Triad11Tilt x y L R e := by
  have ha := right_mem_Icc.mpr ((neg_neg_of_pos hx).trans hy).le
  apply triad11_shift hx hy hb ha (F := triad11B y f d) (scale := fun t => t) (fun _ ht => ht.1)
  intro z hz
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : triad11Along y t z ∈ Ioc (-x) y := by
    refine ⟨hz.1.trans_le ?_,(triad11_along ha (Ioo_subset_Icc_self hz) ht).2⟩
    unfold triad11Along
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hz.2.le)]
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    triad11_B_rule (t := t) hz.2.ne (hd _ (h t ht)) (he _ (h t ht))
  refine ⟨(triad11_B_law (d:=d) z hf).1,(triad11_B_law (d:=d) z hf).2,?_,?_⟩
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  exact fun t ht => hD t (Ioo_subset_Icc_self ht)

end Selection
