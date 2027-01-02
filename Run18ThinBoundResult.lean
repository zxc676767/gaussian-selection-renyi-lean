import Run18ThinBoundAtom
import Run18TinyMinResult

/-! In any ambient dimension, a minimizer has bounded support or more than exponentially many followers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thinbound18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/2) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ),
      (((positiveSupport p).card-1:ℕ):ℝ) ≤ exp (a*centerlaw18K (b i)) →
      Orbit11Opt false (1+b i) (f i) p → (positiveSupport p).card ≤ d+1 := by
  let s := tailtay18C*(m*(rung18P m 1+1))
  obtain ⟨δ,hδ,ht⟩ := thinbound18_atom hp hb hm ha (s+1)
  obtain ⟨d,hd⟩ := exists_nat_gt ((m+1)/δ)
  refine ⟨d+1,Nat.succ_pos _,?_⟩
  filter_upwards [ht,star18_window hp hb hm,centerlaw18_domain hp hb hm,
    (trcross18_value 1 hp hb hm).eventually (gt_mem_nhds (lt_add_of_pos_right s zero_lt_one))]
    with i hi hs hh hv
  intro n p hn ho
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hj' (k) := hj k (Finset.mem_univ k)
  have hu : 0 < b i := by linarith only [hh.1]
  have hz := (tinymin18_bound hu hh.2.1 ho).trans hv.le
  have hd' : ((star18Set p j).card : ℝ) ≤ exp (a*centerlaw18K (b i)) := by
    rwa [star18Set,Finset.card_erase_of_mem (mem_positiveSupport.mpr (tailmass18_pos ho.1 hj'))]
  have hx := hi n p j hd' ho hj' hz
  exact (tinymin18_count hh.1 hh.2.1 ho hj' (hs _ p j ho.1 ho.2.1 hj') hδ hx hd).trans
    (by omega)

end Selection
