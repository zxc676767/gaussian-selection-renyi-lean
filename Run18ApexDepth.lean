import Run18ApexMass
import Run18ApexRatio
import Run18RaceLevel

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

theorem apex18_depth (hb : 0 < b) (hh' : h ∈ Ioo (0:ℝ) (log 2)) (hp : Orbit11Opt false (1+b) h p) (he : ¬smallEnd p) :
    rare18T b h ≤ 2*log (1+2*dagger18Z) := by
  have ha : 1 < 1+b := by linarith only [hb]
  obtain ⟨v,hs⟩ := min_solution ha hp.1 hp.2.1 hp.2.2
  have hr := (theorem170 ha hp.1 hp.2.1).1 hp.2.2
  obtain ⟨i,j,k,hk,hkj,hji,hne,hj⟩ := apex18_mass hb hh'.2 hp.1 hp.2.1 hr he
  have hh := hs.apex18_ratio hb hk hkj hji hne
  have ht : b*(log (p i)-log (p j)) ≤ log (1+2*dagger18Z) := by
    apply hh
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hp.2.2 q ⟨hq.1,hq.2.1⟩
  have hl := log_le_log (hk.trans_eq hkj) hj
  rw [log_mul hh'.1.ne' ((hk.trans_eq hkj).trans hji).ne'] at hl
  unfold rare18T
  linarith only [ht,mul_le_mul_of_nonneg_left hl hb.le]

theorem apex18_binary (s : Rare18Level b h) (hp : Orbit11Opt false (1+b) h p)
    (hd : 2*log (1+2*dagger18Z) < rare18T b h) :
    (positiveSupport p).card = 2 := by
  have hb := s.order.1
  have he : smallEnd p := by
    by_contra h'
    exact hd.not_le (apex18_depth hb s.level hp h')
  have hr := (rare18_support s hp).1
  have hk := smallEnd_support (show 1 < 1+b by linarith only [hb]) hp.1 hp.2.1 he
  have hh : (positiveSupport p).card ≤ 2 := by
    rw [hk]
    exact Nat.ceil_le.mpr (by
      push_cast
      exact ((lt_log_iff_exp_lt (by norm_num)).mp s.level.2).le)
  omega

end Selection
