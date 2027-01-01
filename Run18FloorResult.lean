import Run18FloorTop

/-! Simultaneous limits of the optimum, the actual support and the
largest mass. Neither a choice of ordering nor uniqueness is assumed. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t z : ℝ}

def Floor18Limits (l : Filter ι) (b : ι → ℝ) (p : ∀ i, Fin (n i) → ℝ) (t z : ℝ) : Prop :=
  Tendsto (fun i => √(b i)*gaussianWidth (p i)) l (𝓝 (floor18A t*floor18F z)) ∧
  Tendsto (fun i => 2*b i*log (positiveSupport (p i)).card) l (𝓝 z) ∧
  Tendsto (fun i => topValue (p i)) l (𝓝 (floor18H t z))

theorem floor18_cases (ho : ∀ᶠ i in l, 0 < b i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t)) (ht' : 0 < t) :
    ∀ᶠ i in l, Floor18Case (b i) (h i) (p i) := by
  obtain ⟨x,hx,hy⟩ := exists_between ht'
  filter_upwards [ho,(tendsto_order.mp ht).1 x hy,
    (tendsto_order.mp (floor18_mesh_limit hb)).2 x hx] with i hi hh hl
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) hi.1
  exact ⟨hi.1,lt_of_mul_lt_mul_left (hl.trans hh) hp.le,hi.2⟩

theorem floor18_result (ho : ∀ᶠ i in l, 0 < b i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t))
    (hv : Tendsto (fun i => floor18V (n i) (b i) (h i)) l (𝓝 z))
    (ht' : 0 < t) (hz : 0 < z) : Floor18Limits l b p t z := by
  have hc := floor18_cases ho hb ht ht'
  exact ⟨floor18_width hc hb ht hv ht' hz,floor18_support hc hb ht hv ht' hz,
    floor18_head hc hb ht hv ht' hz⟩

end Selection
