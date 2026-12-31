import Orbit11Length
import Orbit11Continuous

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d x y : ℝ}

def orbit11Unit (x : ℝ) := x/(1+x)
def orbit11Lift (t : ℝ) := t/(1-t)
def orbit11Encode (x : ℝ) := orbit11Unit (exp x)
def orbit11Decode (t : ℝ) := log (orbit11Lift t)

theorem orbit11_unit (hx : 0 < x) : orbit11Unit x ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < 1+x := by positivity
  exact ⟨div_pos hx hp,(div_lt_one hp).mpr (by linarith)⟩

theorem orbit11_lift (hx : 0 < x) : orbit11Lift (orbit11Unit x) = x := by
  have hp : 0 < 1+x := by positivity
  have hy := sub_pos.mpr (orbit11_unit hx).2
  rw [orbit11Lift,div_eq_iff hy.ne',orbit11Unit]
  field_simp

theorem orbit11_lift_lt (hx : x ∈ Ioo (0:ℝ) 1) (hy : 0 < y) :
    orbit11Lift x < y ↔ x < orbit11Unit y := by
  rw [orbit11Lift,orbit11Unit,div_lt_iff₀ (sub_pos.mpr hx.2),lt_div_iff₀ (by positivity)]
  constructor <;> intro e <;> linarith only [e]

theorem orbit11_encode (x : ℝ) : orbit11Encode x ∈ Ioo (0:ℝ) 1 :=
  orbit11_unit (exp_pos _)

theorem orbit11_decode (x : ℝ) : orbit11Decode (orbit11Encode x) = x := by
  rw [orbit11Decode,orbit11Encode,orbit11_lift (exp_pos _),log_exp]

theorem orbit11_encode_strict : StrictMono orbit11Encode := by
  intro x y h
  rw [orbit11Encode,orbit11Encode,orbit11Unit,orbit11Unit,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [exp_lt_exp.mpr h]

theorem orbit11_encode_cont : Continuous orbit11Encode :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
    (fun z => (by positivity : (0:ℝ) < 1+exp z).ne')

/-- Invert the entropy level using a bounded integral, with the angle fixed. -/
def orbit11Direct (k l m : ℕ) (α h u : ℝ) :=
  orbit11Lift (orbit11Length (fun t =>
    orbit11Power k l m α u (orbit11Lift t) < exp ((1-α)*h)))

theorem orbit11_direct_scale (H : Orbit11Shape k l m u) (ha : 1 < α)
    (hs : Orbit11Scale k l m α h u d) : orbit11Direct k l m α h u = d := by
  unfold orbit11Direct
  conv_rhs => rw [← orbit11_lift hs.1]
  apply congrArg orbit11Lift
  refine orbit11_length_cut (orbit11_unit hs.1) (fun x hx => ?_)
  have hp : 0 < orbit11Lift x := div_pos hx.1 (sub_pos.mpr hx.2)
  rw [← hs.2,(H.power_strict ha).lt_iff_lt (mem_Ici.mpr hp.le) (mem_Ici.mpr hs.1.le)]
  exact orbit11_lift_lt hx hs.1

theorem orbit11_direct_eq (H : Orbit11Shape k l m u) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    orbit11Direct k l m α h u = orbit11Radius k l m α h u :=
  orbit11_direct_scale H ha (H.scale ha lo hi)

end Selection
