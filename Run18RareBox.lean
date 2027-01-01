import Run18RareRange
import Run18RareUpper
import Run18RareScale

noncomputable section
open Real Set
namespace Selection

structure Rare18Box {n : ℕ} (b h : ℝ) (p : Fin n → ℝ) (i : Fin n) (c : ℝ) : Prop where
  pars : Rare18Level b h
  size : 1 < n
  atom : Floor18Atom p i c
  ent : entropy (1+b) p = h
  head : exp (-h) ≤ p i
  half : 1/2 < p i

variable {n : ℕ} {b h c : ℝ} {p : Fin n → ℝ} {i : Fin n}

theorem Rare18Box.band (s : Rare18Box b h p i c) :
    let d := 1-p i
    let y := rare18T b d
    let u := floor18U (n-1) b
    d ∈ Ioo (0:ℝ) 1 ∧ rare18T b h ≤ y ∧ y ≤ rare18T b h+rare18Error b ∧
    d*floor18A (y+u) ≤ rare18Q b h ∧ rare18Q b h ≤ d*(floor18A (y+u)+b) := by
  have hn := s.size
  have hp := (s.atom.mass hn).1
  have hd := sub_pos.mpr hp.2
  have hb := s.pars.order.1
  have he := s.atom.power hn (by linarith only [hb]) s.ent
  have hx := rare18_power (show 0 < n-1 by omega) hb hp he
  have hh : 1-p i ≤ h := by linarith only [add_one_le_exp (-h),s.head]
  have hu := rare18_range s.pars hd hh hx.2
  exact ⟨⟨hd,sub_lt_self _ hp.1⟩,hu.1,hu.2,hx⟩

theorem rare18_box (s : Rare18Level b h) (hn : 1 < n)
    (he : entropy (1+b) p = h) (ht : Floor18Atom p i c) :
    ∃ j v, Rare18Box b h p j v := by
  obtain ⟨j,v,hv,hj,hh⟩ := rare18_orient hn s.order.1 s.level.2 he ht
  exact ⟨j,v,s,hn,hv,he,hj,hh⟩

end Selection
