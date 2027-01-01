import TorusQuadraticCoreClosure
import TorusQuadraticCoreDiagonal

/-! Sharp operator interpretation of the estimate. Nonempty active windows
are already unbounded on neutral finite-occupation kets. -/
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
namespace Essential
variable {m : ℕ} {A : Finset Site} {x' y' : Space}

open AntiWick.Infinite (momentum basis_mem)

private theorem offset_witness (s c : ℝ) (t : ℝ) {i : Site}
    (hi : i ∈ A) (n : ℕ) :
    ∃ μ, momentum μ = 0 ∧
      offset s c A t μ = offset s c A t 0 + n * (2 * Pair.A (Pair.gain s c i) t) := by
  induction n with
  | zero => exact ⟨0,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨μ,hμ,he⟩ := ih
    refine ⟨Pair.left i ::ₘ Pair.right i ::ₘ μ,(pair_charge i μ).trans hμ,?_⟩
    rw [offset_step s c t hi,he,Nat.cast_succ]
    ring

theorem hamiltonian_unbounded (s : ℝ) (hc : c ≠ 0) (ha : A.Nonempty) (t R : ℝ) :
    ∃ v : ↥(hamiltonian s c A t).D, v.val ∈ neutral ∧ ‖v.val‖ = 1 ∧
      (∃ n, ParticleCap v.val n) ∧ R < ‖(hamiltonian s c A t).H v‖ := by
  obtain ⟨i,hi⟩ := ha
  let b := 2 * Pair.A (Pair.gain s c i) t
  have hb : b ≠ 0 := by
    have hk := siteFreq_pos i
    unfold b Pair.A Pair.gain
    exact mul_ne_zero (by norm_num) (mul_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hc)
        (Real.exp_pos _).ne') hk.ne') (by norm_num)) (by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt ((R + |offset s c A t 0|) / |b|)
  obtain ⟨μ,hμ,he⟩ := offset_witness s c t hi n
  have hv : R < |offset s c A t μ| := by
    have h := (div_lt_iff₀ (abs_pos.mpr hb)).mp hn
    have h1 := abs_sub (offset s c A t μ) (offset s c A t 0)
    rw [show offset s c A t μ - offset s c A t 0 = (n:ℝ)*b by rw [he,add_sub_cancel_left],
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h1
    linarith only [h,h1]
  have hu := (basis AllMode).orthonormal.1 μ
  refine ⟨⟨basis AllMode μ,cap_mem s c A t (cap_basis μ)⟩,basis_mem μ hμ,
    hu,⟨_,cap_basis μ⟩,?_⟩
  change R < ‖operator s c A t ⟨basis AllMode μ,cap_mem s c A t (cap_basis μ)⟩‖
  rw [operator_cap s c A t (cap_basis μ)]
  have he' := norm_inner_le_norm (𝕜:=ℂ) (basis AllMode μ)
    (core s c A (μ.card+2) t (basis AllMode μ))
  rw [core_diagonal s c A t μ (by omega),Complex.norm_real,Real.norm_eq_abs,hu,one_mul] at he'
  exact hv.trans_le he'

theorem uniform_error (w : Window u a) (ρ : TorusQuantum.Width) (A : Finset Site) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β → β.hbar < δ →
      ∀ t : ℝ, |t| ≤ a → ∀ (x : Space) (hx : ParticleCap x n), ‖x‖ ≤ 1 →
      ‖(β.hbar:ℂ)⁻¹ • (active β ρ w A 0 t).op x -
        (hamiltonian s c A t).H ⟨x,cap_mem s c A t hx⟩‖ < ε := by
  obtain ⟨C,hC,h⟩ := core_error w ρ A
  refine ⟨ε / (C * ((n:ℝ)+4)^2),by positivity,fun β hm hb t ht x hx hu => ?_⟩
  change ‖_ - operator s c A t ⟨x,cap_mem s c A t hx⟩‖ < ε
  rw [operator_cap s c A t hx]
  refine (h β hm t ht n (n+2) le_rfl x hx).trans_lt ?_
  have hp := β.hbar_pos
  refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hu) ?_
  rw [mul_comm C,mul_assoc]
  exact (lt_div_iff₀ (by positivity)).mp hb

theorem operator_continuous (s c : ℝ) (A : Finset Site) (hx : ParticleCap x n) :
    Continuous (fun t : ℝ => (hamiltonian s c A t).H ⟨x,cap_mem s c A t hx⟩) := by
  change Continuous (fun t => operator s c A t ⟨x,cap_mem s c A t hx⟩)
  simp only [operator_cap s c A _ hx]
  exact (core_continuous s c A (n+2)).clm_apply continuous_const

#print axioms hamiltonian_unbounded
#print axioms uniform_error
#print axioms operator_continuous
#print axioms selfadjoint_closure
end Essential
end ADM.Quantum.Osgood.Quadratic
