import Orbit12Length

/-! An abstract comparison principle on a rectangle. Local forward
improvement along supporting directions suffices, including when
the first corner has a strictly smaller active support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def orbit12Square := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

structure Orbit12Box (G H : ℝ × ℝ → ℝ) (w : ℝ) : Prop where
  cg : ContinuousOn G orbit12Square
  ch : ContinuousOn H orbit12Square
  left : ∀ t ∈ Ioc (0:ℝ) 1, w < G (0,t)
  top : ∀ s ∈ Ico (0:ℝ) 1, w < G (s,1)
  bottom : ∀ s ∈ Ioc (0:ℝ) 1, G (s,0) < w ∧ H (s,0) < H (0,0)
  right : ∀ t ∈ Ico (0:ℝ) 1, H (1,t) < H (1,1)
  advance : ∀ s t r, s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → s < r → r ≤ 1 →
    ∃ u v, u ∈ Ioc s r ∧ v ∈ Ioc t 1 ∧ G (u,v) ≤ G (s,t) ∧ H (s,t) < H (u,v)

namespace Orbit12Box

variable {G H : ℝ × ℝ → ℝ} {w s t r : ℝ} (T : Orbit12Box G H w)
include T

theorem compact (r t : ℝ) :
    IsCompact {z ∈ orbit12Square | G z ≤ w ∧ z.1 ≤ r ∧ t ≤ z.2} := by
  have h : IsCompact orbit12Square := isCompact_Icc.prod isCompact_Icc
  have he : {z ∈ orbit12Square | G z ≤ w ∧ z.1 ≤ r ∧ t ≤ z.2} =
      {z ∈ orbit12Square | G z ≤ w} ∩ {z : ℝ × ℝ | z.1 ≤ r} ∩ {z : ℝ × ℝ | t ≤ z.2} := by
    ext z
    simp only [mem_setOf_eq,mem_inter_iff,and_assoc]
  rw [he]
  exact ((h.of_isClosed_subset
    (h.isClosed.isClosed_le T.cg (continuousOn_const (c := w))) (fun _ h => h.1)).inter_right
      (isClosed_le continuous_fst continuous_const)).inter_right
        (isClosed_le continuous_const continuous_snd)

theorem reach (hs : 0 ≤ s) (ht : t ∈ Ioc (0:ℝ) 1) (hr : s ≤ r) (hr' : r ≤ 1)
    (hw : G (s,t) ≤ w) : ∃ v ∈ Ioc (0:ℝ) 1, G (r,v) ≤ w ∧ H (s,t) ≤ H (r,v) := by
  have he : (s,t) ∈ {z ∈ orbit12Square | G z ≤ w ∧ z.1 ≤ r ∧ t ≤ z.2} :=
    ⟨⟨⟨hs,hr.trans hr'⟩,ht.1.le,ht.2⟩,hw,hr,le_rfl⟩
  obtain ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hg,har,htb⟩,hm⟩ := (T.compact r t).exists_isMaxOn
    ⟨(s,t),he⟩ (T.ch.mono (fun _ h => h.1))
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨ht.1.trans_le htb,hb.2⟩
  have heq : a = r := by
    refine le_antisymm har (le_of_not_gt fun h => ?_)
    have ha0 : 0 < a := ha.1.lt_of_ne fun h0 => by
      change 0 = a at h0
      subst a;exact (T.left b hb').not_le hg
    have hb1 : b < 1 := hb.2.lt_of_ne fun h1 => by
      change b = 1 at h1
      subst b;exact (T.top a ⟨ha.1,h.trans_le hr'⟩).not_le hg
    obtain ⟨u,v,hu,hv,hg',hh'⟩ := T.advance a b r ⟨ha0,h.trans_le hr'⟩ ⟨hb'.1,hb1⟩ h hr'
    exact hh'.not_le (isMaxOn_iff.mp hm (u,v)
      ⟨⟨⟨ha.1.trans hu.1.le,hu.2.trans hr'⟩,hb.1.trans hv.1.le,hv.2⟩,
        hg'.trans hg,hu.2,htb.trans hv.1.le⟩)
  subst a
  exact ⟨b,hb',hg,isMaxOn_iff.mp hm (s,t) he⟩

theorem improve (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hw : G (s,t) ≤ w) :
    H (s,t) < H (1,1) := by
  obtain ⟨u,v,hu,hv,hg,hh⟩ := T.advance s t 1 hs ht hs.2 le_rfl
  obtain ⟨y,hy,_,he⟩ := T.reach (hs.1.trans hu.1).le ⟨ht.1.trans hv.1,hv.2⟩ hu.2 le_rfl (hg.trans hw)
  refine (hh.trans_le he).trans_le ?_
  rcases hy.2.eq_or_lt with h|h
  · rw [h]
  exact (T.right y ⟨hy.1.le,h⟩).le

theorem near (hr : 0 < r) (hr' : r ≤ 1) {m : ℝ} (hm : m < H (0,0)) :
    ∃ v ∈ Ioc (0:ℝ) 1, G (r,v) ≤ w ∧ m < H (r,v) := by
  have h0 : (0,0) ∈ orbit12Square := ⟨⟨le_rfl,zero_le_one⟩,le_rfl,zero_le_one⟩
  have hbase : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝[>] 0) (𝓝[orbit12Square] (0,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(tendsto_id.prod_mk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact ⟨Ioo_subset_Icc_self hx,le_rfl,zero_le_one⟩
  have hnear := ((T.ch (0,0) h0).tendsto.comp hbase).eventually (lt_mem_nhds hm)
  obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 r from
    Ioo_mem_nhdsGT hr).and hnear).exists
  have hxr : x ∈ Ioc 0 (1:ℝ) := ⟨hx.1,hx.2.le.trans hr'⟩
  have hx0 : (x,0) ∈ orbit12Square := ⟨⟨hx.1.le,hxr.2⟩,le_rfl,zero_le_one⟩
  have hu : Tendsto (fun y : ℝ => (x,y)) (𝓝[>] 0) (𝓝[orbit12Square] (x,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(tendsto_const_nhds.prod_mk_nhds tendsto_id).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    exact ⟨hx0.1,Ioo_subset_Icc_self hy⟩
  have hg := ((T.cg (x,0) hx0).tendsto.comp hu).eventually (gt_mem_nhds (T.bottom x hxr).1)
  have hh := ((T.ch (x,0) hx0).tendsto.comp hu).eventually
    (lt_mem_nhds (show m < H (x,0) from hx'))
  obtain ⟨y,hy,hy',hy''⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (hg.and hh)).exists
  obtain ⟨v,hv,hv',ht⟩ := T.reach hx.1.le ⟨hy.1,hy.2.le⟩ hx.2.le hr'
    (show G (x,y) < w from hy').le
  exact ⟨v,hv,hv',(show m < H (x,y) from hy'').trans_le ht⟩

theorem corners : H (0,0) < H (1,1) := by
  let r : ℝ := 1/2
  have hr : r ∈ Ioo (0:ℝ) 1 := by norm_num [r]
  let D := {z ∈ orbit12Square | G z ≤ w ∧ z.1 ≤ r ∧ 0 ≤ z.2}
  have hd : IsCompact (D ∩ {z | z.1 = r}) :=
    (T.compact r 0).inter_right (isClosed_eq continuous_fst continuous_const)
  have he : (r,0) ∈ D ∩ {z | z.1 = r} :=
    ⟨⟨⟨Ioo_subset_Icc_self hr,le_rfl,zero_le_one⟩,(T.bottom r ⟨hr.1,hr.2.le⟩).1.le,
      le_rfl,le_rfl⟩,rfl⟩
  obtain ⟨⟨a,t⟩,⟨⟨⟨_,ht⟩,hg,_,_⟩,ha⟩,hm⟩ := hd.exists_isMaxOn ⟨_,he⟩
    (T.ch.mono (fun _ h => h.1.1))
  change a = r at ha
  subst a
  have hle : H (0,0) ≤ H (r,t) := by
    by_contra! h
    obtain ⟨v,hv,hg',hh⟩ := T.near hr.1 hr.2.le h
    exact hh.not_le (isMaxOn_iff.mp hm (r,v)
      ⟨⟨⟨Ioo_subset_Icc_self hr,hv.1.le,hv.2⟩,hg',le_rfl,hv.1.le⟩,rfl⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => by
    change 0 = t at h
    subst t;exact (T.bottom r ⟨hr.1,hr.2.le⟩).2.not_le hle
  have ht1 : t < 1 := ht.2.lt_of_ne fun h => by
    change t = 1 at h
    subst t;exact (T.top r ⟨hr.1.le,hr.2⟩).not_le hg
  exact hle.trans_lt (T.improve hr ⟨ht0,ht1⟩ hg)

end Orbit12Box
end Selection
