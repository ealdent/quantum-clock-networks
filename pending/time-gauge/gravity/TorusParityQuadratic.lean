import TorusParityRamp

/-! # All bounded time-dependent parity competitors have at most quadratic response -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

attribute [local instance] TorusUnitary.Path.realE
variable {A : Family} {x : ↥neutral} {κ h D M : ℝ}

def Limited (i j k : Site) (A : Family) (κ s h D M : ℝ) :=
  ∀ v ∈ Icc 0 D, (A h).H (s+h*v) ∈ Alternatives i j k ∧ |κ| * ‖(A h).H (s+h*v)‖ ≤ M

theorem excursion (hh : 0 < h) (hx : ‖x‖ = 1) (hb : Limited i j k A κ s h D M)
    {v : ℝ} (hv : v ∈ Icc 0 D) : ‖path A κ s h x v - x‖ ≤ M*v := by
  have h1 (r : ℝ) (_ : r ∈ Icc 0 D) := (path_derivative A κ s x hh r).differentiableAt
  have h2 (r : ℝ) (hr : r ∈ Icc 0 D) : ‖deriv (path A κ s h x) r‖ ≤ M := by
    rw [(path_derivative A κ s x hh r).deriv,norm_smul,norm_mul,norm_neg,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    have he := ((A h).H (s+h*r)).le_opNorm (path A κ s h x r)
    rw [path_norm,hx,mul_one] at he
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans (hb r hr).2
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le h1 h2
    ⟨le_rfl,hv.1.trans hv.2⟩ hv
  rwa [path_start,sub_zero,Real.norm_eq_abs,abs_of_nonneg hv.1] at he

theorem suppression (ht : Triad i j k) (hx : ‖x‖ = 1) (hx' : OnTriangle i j k x)
    (hh : 0 < h) (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : Limited i j k A κ s h D M) :
    |reading k A κ s h x D - chance k (launch k x)| ≤ 2*M^2*D^2 := by
  have h1 (r : ℝ) (_ : r ∈ Icc 0 D) := (derivative k A κ s x hh r).differentiableAt
  have h2 (r : ℝ) (hr : r ∈ Icc 0 D) :
      ‖deriv (reading k A κ s h x) r‖ ≤ 2*M^2*D := by
    let B := (A h).H (s+h*r)
    have hp : ‖launch k x‖ = 1 := (launch_norm k x).trans hx
    have hy := (path_norm A κ s (launch k x) h r).trans hp
    have hu : velocity k B (launch k x) = 0 := by
      rw [velocity,flux k x ((A h).hermitian (s+h*r)),offset_zero ht hx' (hb r hr).1]
      simp
    have hv := velocity_state k B hp hy
    rw [hu,sub_zero] at hv
    have he := (excursion hh hp hb hr).trans (mul_le_mul_of_nonneg_left hr.2 hM)
    rw [(derivative k A κ s x hh r).deriv,Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul_of_nonneg_left (hv.trans
      (mul_le_mul_of_nonneg_left he (by positivity))) (abs_nonneg κ)).trans
    calc
      _ = 2 * (|κ| * ‖B‖) * (M*D) := by ring
      _ ≤ 2 * M * (M*D) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb r hr).2 zero_le_two) (by positivity)
      _ = _ := by ring
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le h1 h2
    ⟨le_rfl,hD⟩ ⟨hD,le_rfl⟩
  rw [at_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hD] at he
  exact he.trans_eq (by ring)

#print axioms excursion
#print axioms suppression

end ADM.Quantum.TorusAtlas.Clip.WaveParity
