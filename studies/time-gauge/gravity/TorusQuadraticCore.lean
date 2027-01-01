import TorusQuadraticCoreMatrix

/-! The physically clipped generator, divided by hbar, converges in norm on
each particle sector to the same hbar-independent quadratic Hamiltonian.
The gain and all anti-Wick constants are included, with no phase subtraction. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}

theorem core_error_at (hm : Pair.Matched s β) (ρ : TorusQuantum.Width) (w : Window u a)
    (A : Finset Site) (t : ℝ) (hn : n+2 ≤ N) (hx : ParticleCap x n) :
    ‖(β.hbar:ℂ)⁻¹ • (active β ρ w A 0 t).op x - core s c A N t x‖ ≤
      2 * (∑ i ∈ A, corePrice s c a i t) * β.hbar * ((n:ℝ)+4)^2 * ‖x‖ := by
  have hb := β.hbar_pos
  have hnz : (β.hbar:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  apply le_of_mul_le_mul_left _ hb
  have hh : ‖(β.hbar:ℂ)‖ = β.hbar := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  nth_rw 1 [← hh]
  rw [← norm_smul,smul_sub,smul_inv_smul₀ hnz]
  have he := capped_test (fun _ _ hy => core_matrix_error hm ρ w A t hy hx hn)
  exact he.trans_eq (by ring)

theorem core_error (w : Window u a) (ρ : TorusQuantum.Width) (A : Finset Site) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t, |t| ≤ a →
      ∀ n N : ℕ, n+2 ≤ N → ∀ x : Space, ParticleCap x n →
        ‖(β.hbar:ℂ)⁻¹ • (active β ρ w A 0 t).op x - core s c A N t x‖ ≤
          C * β.hbar * ((n:ℝ)+4)^2 * ‖x‖ := by
  obtain ⟨C,hC,h⟩ := corePrice_bound s c a A
  refine ⟨C,hC,fun β hm t ht n N hn x hx => (core_error_at hm ρ w A t hn hx).trans ?_⟩
  have hb := β.hbar_pos
  gcongr
  exact h t ht

#print axioms core_sa
#print axioms core_continuous
#print axioms core_bound
#print axioms core_neutral
#print axioms core_cap
#print axioms core_stable
#print axioms core_error_at
#print axioms core_error
end ADM.Quantum.Osgood.Quadratic
