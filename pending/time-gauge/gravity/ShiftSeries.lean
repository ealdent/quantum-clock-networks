import ShearSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import ReciprocalEscape

/-! # A Banach space of smooth spatial shift profiles at arbitrary rapidly growing frequencies -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
open Shear (wave wave_smooth wave_bound wave_deriv signal signal_bound geometric)
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

abbrev B := BoundedContinuousFunction ℕ ℝ

variable (K : Frequencies) (c : ℕ → ℝ)

def term (b : B) (j : ℕ) (x : ℝ) : ℝ := b j * wave K j (x+c j)

theorem regular (b : B) (j : ℕ) : ContDiff ℝ ∞ (term K c b j) :=
  contDiff_const.mul ((wave_smooth K j).comp (contDiff_id.add contDiff_const))

theorem dbound (b : B) (j k : ℕ) (hk : k+j ≤ 2*(j+1)+1) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (term K c b j) x‖ ≤ ‖b‖ * (2:ℝ)⁻¹ ^ j := by
  have d : ContDiff ℝ k (fun z : ℝ => wave K j (z+c j)) :=
    ((wave_smooth K j).of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤) : (k : WithTop ℕ∞) ≤ ∞)).comp (contDiff_id.add contDiff_const)
  unfold term
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul d.contDiffAt,
    norm_mul,iteratedDeriv_comp_add_const]
  refine mul_le_mul (b.norm_coe_le_norm j) ?_ (norm_nonneg _) (norm_nonneg _)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact wave_bound K j k hk _

theorem term_bound (b : B) (j : ℕ) (x : ℝ) :
    ‖term K c b j x‖ ≤ ‖b‖ * (2:ℝ)⁻¹ ^ j := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero] using
    dbound K c b j 0 (by omega) x

theorem term_sum (b : B) (x : ℝ) : Summable (fun j => term K c b j x) :=
  (geometric.mul_left ‖b‖).of_norm_bounded fun j => term_bound K c b j x

theorem dsingle_bound (b : B) (j : ℕ) (x : ℝ) :
    ‖deriv (term K c b j) x‖ ≤ ‖b‖ * (2:ℝ)⁻¹ ^ j := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one] using
    dbound K c b j 1 (by omega) x

def path (b : B) : Shear.Profile where
  g x := ∑' j, term K c b j x
  smooth := by
    refine contDiff_tsum_of_eventually (v:=fun _ j => ‖b‖ * (2:ℝ)⁻¹ ^ j)
      (regular K c b) (fun _ _ => geometric.mul_left ‖b‖) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k] with j hj
    exact dbound K c b j k (by omega)
  periodic := by
    intro x
    refine tsum_congr fun j => ?_
    rw [term,term,add_right_comm]
    simp only [wave,mul_add,Real.cos_add_nat_mul_two_pi]

def profile (p : Shear.Profile) : R :=
  ⟨fun x => p.g (x 0),p.smooth.comp (contDiff_apply ℝ ℝ (0:I)),by
    intro i x
    by_cases e : i = 0 <;> simp [axis,e,p.periodic _]⟩

theorem profile_d (p : Shear.Profile) (x : Point) :
    eval x (chart.d 0 (profile p)) = deriv p.g (x 0) := by
  have h := hasDerivAt_axis 0 (profile p) x 0
  simp only [zero_smul,add_zero] at h
  have d : HasDerivAt (fun t : ℝ => (x + t • axis 0) 0) 1 0 := by
    simpa [axis] using (hasDerivAt_id' (0:ℝ)).const_add (x 0)
  have e := ((p.smooth.differentiable (by simp)) _).hasDerivAt.comp (0:ℝ) d
  simpa only [zero_smul,add_zero,mul_one] using h.unique e

def directions : B →ₗ[ℝ] R where
  toFun b := profile (path K c b)
  map_add' b d := by
    apply eval_ext
    intro x
    rw [map_add]
    change ∑' j, term K c (b+d) j (x 0) =
      ∑' j, term K c b j (x 0) + ∑' j, term K c d j (x 0)
    rw [← (term_sum K c b _).tsum_add (term_sum K c d _)]
    apply tsum_congr
    intro j
    exact add_mul (b j) (d j) _
  map_smul' r b := by
    apply eval_ext
    intro x
    rw [RingHom.id_apply,map_smul,smul_eq_mul]
    change ∑' j, term K c (r • b) j (x 0) = r * ∑' j, term K c b j (x 0)
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    exact mul_assoc r (b j) _

theorem sum_bound {f : ℕ → ℝ} {b : B} (h : ∀ j, ‖f j‖ ≤ ‖b‖ * (2:ℝ)⁻¹ ^ j) :
    |∑' i, f i| ≤ 2 * ‖b‖ := by
  rw [← Real.norm_eq_abs]
  have hsum := geometric.mul_left ‖b‖
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) h hsum
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum h hsum).trans ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

theorem directions_bound (b : B) (x : Point) : |eval x (directions K c b)| ≤ 2 * ‖b‖ :=
  sum_bound (fun j => term_bound K c b j (x 0))

theorem directions_d_bound (b : B) (x : Point) :
    |eval x (chart.d 0 (directions K c b))| ≤ 2 * ‖b‖ := by
  change |eval x (chart.d 0 (profile (path K c b)))| ≤ _
  rw [profile_d]
  change |deriv (fun x => ∑' j, term K c b j x) (x 0)| ≤ _
  rw [deriv_tsum (geometric.mul_left ‖b‖)
    (fun j => (regular K c b j).differentiable (by simp))
    (dsingle_bound K c b) (term_sum K c b 0)]
  exact sum_bound (fun j => dsingle_bound K c b j _)

#print axioms dbound
#print axioms profile_d
#print axioms directions_bound
#print axioms directions_d_bound
end ADM.Quantum.ShiftBound
