import Run18BulkExtract
import Run18RayOrder

/-! Sufficient test for the entire maximum branch at a given order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {u : Fin n → ℝ} {a D h T : ℝ}

theorem bulk18_head (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hm : Orbit11Opt true a h u) (hr : ¬rankUpper u)
    (hd : 0 < D) (hD : D ≤ bulk18Space n (a-1)) :
    Bulk18Head u (exp (-bulk18Budget D)) := by
  obtain ⟨v,hs,hf⟩ := max_solution ha hh.1 hh.2 hm.1 hm.2.1 hm.2.2
  refine hs.bulk18_shape ha hf hr ?_ hd hD
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp hm.2.2 q ⟨hq.1,hq.2.1⟩

theorem bulk18_upper (hn : 2 < n) (ha : 1 < a) (ht : a ≤ 2)
    (hh : h ∈ Ioo 0 (log n)) (hm : Orbit11Opt true a h u)
    (hd : 0 < D) (hD : D ≤ bulk18Space n (a-1))
    (hT : (1/(n:ℝ))^(a-1)/exp (-bulk18Budget D) ≤ T)
    (hs : Group18Test (barrier18K (n-1)) a (bulk18Budget D) T (exp (-bulk18Budget D))) :
    rankUpper u := by
  by_contra hr
  have hc := bulk18_head ha hh hm hr hd hD
  have hf := gaussian_max_full_support hm.1 ha hh.1 hm.2.1 hm.2.2
  obtain ⟨b,p,q,hb,hp,hq,hdis,he,hR,hq',i,j,hne,hi,hj⟩ := hc.extract hm.1 hf ha ht
  subst u
  have heq := hm.2.1
  subst h
  exact hs.exclude hn rfl hp hq hdis hb ha hm hh (bulk18_positive hd).le hR
    (hq'.trans hT) hne hi hj

theorem bulk18_all (hn : 2 < n) (ha : 1 < a) (ht : a ≤ 2)
    (hd : 0 < D) (hD : D ≤ bulk18Space n (a-1))
    (hT : (1/(n:ℝ))^(a-1)/exp (-bulk18Budget D) ≤ T)
    (hs : Group18Test (barrier18K (n-1)) a (bulk18Budget D) T (exp (-bulk18Budget D))) :
    ray18Tau n ≤ a := by
  apply (ray18_iff (by omega : 1 < n) ha).mp
  intro h hh
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
  obtain ⟨hc,hu⟩ := bulk18_upper hn ha ht hh hp hd hD hT hs
  have hf := gaussian_max_full_support hp.1 ha hh.1 hp.2.1 hp.2.2
  obtain ⟨k,l,_,_,he,h1,hk⟩ :=
    near_orbit_pattern true ha hp.1 hf hc (hp.2.1.trans_lt hh.2).ne hu
  have h1' : k = 1 := h1
  refine ⟨p,hp,?_⟩
  rwa [h1',show l = n-1 by omega] at hk

end Selection
