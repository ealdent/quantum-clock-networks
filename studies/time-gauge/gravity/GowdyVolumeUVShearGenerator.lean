import GowdyVolumeUVShearLocal
import GowdyVolumeUVSmoothJac
import GowdyVolumeUVChart

/-! # The generator agrees with the normal-ordered ADM Hamiltonian -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

variable {k : ℝ}

theorem ordered (k b : ℝ) (n : ℕ) :
    Mode.smoothH (omega k n) b =
      Scale.pairHamiltonian k n b - (correction k n b:ℂ) • (1 : Mode.Op) := by
  rw [Scale.pairHamiltonian_eq,Mode.smoothH,Mode.square_eq,Scale.correction_eq,Scale.g_omega,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  simp only [smul_add]
  abel

theorem smooth_site_jacobi (hk : k ≠ 0) (a b : ℝ) (n : ℕ) (z : Labels) :
    SmoothJacobi (omega k n) (fun t => smoothSite k a t n (ray z)) b := by
  simp only [smoothSite_ray hk]
  exact (spin_evolves (omega_ne hk n) a z.val).jacobi (spin_det _ _ _ _)

theorem site_ordered_equation (hk : k ≠ 0) (a b : ℝ) (n : ℕ) (z : Labels) :
    embed (deriv (fun t => smoothSite k a t n (ray z)) b) =
      ((-Complex.I) • (Scale.pairHamiltonian k n b - (correction k n b:ℂ) • (1 : Mode.Op)))
        (embed (smoothSite k a b n (ray z))) := by
  rw [← ordered]
  exact (smooth_site_jacobi hk a b n z).equation

theorem site_vacuum_deriv (hk : k ≠ 0) (a : ℝ) (n : ℕ) :
    HasDerivAt (fun t => smoothSite k a t n (ket 0))
      ((-Complex.I * (shearRate (omega k n) a:ℂ)/4) • ket 1) a := by
  have he := smooth_site_jacobi hk a a n vacLabel
  simp only [ray_vacLabel] at he
  exact he.vacuum (smoothSite_self ..)

#print axioms ordered
#print axioms smooth_site_jacobi
#print axioms site_ordered_equation
#print axioms site_vacuum_deriv

end ADM.Gowdy.VolumeUV
