import Wr9Mark
import Wr9Fields

noncomputable section
open Set Real
namespace Selection

theorem wr9_G_strict :
    StrictMonoOn (fun v => wr9 v wr9G) (Ico (0.06:ℝ) 0.061) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (wr9_cont _).continuousOn ?_
  intro x hx
  have hh := interior_subset hx
  rw [(wr9_diff x wr9G).deriv]
  exact wr9_test wr9_der x (by push_cast;linarith only [hh.1]) (by push_cast;linarith only [hh.2])

theorem wr9_G_jump {y : ℝ} (hy : 1000*millsV y < 400) :
    ∀ u v, u < v → v ≤ y → 0 ≤ wr9F3 u → 0 < wr9F3 v := by
  intro u v huv hvy h
  have hus := wr9_v_increasing huv
  have hvs := wr9_v_increasing.monotone hvy
  unfold wr9F3 at h ⊢
  have h0 := millsV_pos u
  have hl : 0.06 ≤ millsV u := by
    by_contra! he
    have ht := wr9_test wr9_neg (millsV u) (by push_cast;linarith) (by push_cast;linarith)
    rw [wr9_scale,Int.cast_neg,Int.cast_one,neg_one_mul] at ht
    exact (not_lt_of_ge h) (neg_pos.mp ht)
  rcases lt_or_ge (millsV v) 0.061 with hh|hh
  · exact h.trans_lt (wr9_G_strict ⟨hl,hus.trans hh⟩ ⟨hl.trans hus.le,hh⟩ hus)
  exact wr9_test wr9_Gpos (millsV v) (by push_cast;linarith) (by push_cast;linarith)

end Selection
