import OscillatorProfilePhase

/-! # A covariant clock packet detects every nontrivial profile phase -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Superposing the vacuum prevents an overall phase on the first
excitation from disappearing into the projective equivalence. -/
def packet (m c : ℝ) (σ₀ σ : R) := embed 1 + excited m c σ₀ σ

theorem packet_state (m c : ℝ) (σ₀ σ : R) :
    packet m c σ₀ σ = state m c σ₀ σ (embed (1 + field σ₀)) := by
  rw [packet,excited,map_add,map_add,state_core _ _ _ _ 1,Fixed.core_one]

theorem packet_solution (m : ℝ) {c : ℝ} (hc : c ≠ 0) (σ₀ : R) :
    Solution m c (packet m c σ₀) := by
  rw [show packet m c σ₀ = fun σ => state m c σ₀ σ (embed (1 + field σ₀)) from
    funext (packet_state m c σ₀)]
  exact state_solution m hc _ _

theorem packet_covariant (X : Vec R) (m c : ℝ) {σ₀ σ : R}
    (h₀ : Positive σ₀) (h : Positive σ) :
    HasDerivAt (fun t : ℝ => packet m c (σ₀ + t • transport X σ₀)
      (σ + t • transport X σ))
      ((-Complex.I) • embed (D X (onCore m c σ₀ σ (1 + field σ₀)))) 0 := by
  rw [map_add,Fixed.core_one,map_add,D_one,zero_add]
  exact (excited_covariant X m c h₀ h).const_add _

theorem packet_norm (m c : ℝ) (σ₀ σ : R) :
    ‖packet m c σ₀ σ‖ ^ 2 = 1 + avg (σ₀ * σ₀) := by
  rw [packet,norm_add_sq (𝕜 := ℂ),embed_one,excited_orthogonal,excited_norm]
  simp

theorem packet_overlap (m c : ℝ) (σ₀ σ : R) : ⟪embed 1,packet m c σ₀ σ⟫_ℂ = 1 := by
  rw [packet,inner_add_right,embed_inner,form_one,excited_orthogonal,add_zero]

theorem packet_ne (m c : ℝ) (σ₀ σ : R) : packet m c σ₀ σ ≠ 0 := by
  intro h
  have e := packet_overlap m c σ₀ σ
  rw [h,inner_zero_right] at e
  exact zero_ne_one e

theorem state_commute (m c : ℝ) (σ₀ σ ρ τ : R) (ψ : Space) :
    state m c σ₀ σ (state m c ρ τ ψ) = state m c ρ τ (state m c σ₀ σ ψ) := by
  simp only [state,evolve_add,add_comm (-elapsed c σ₀ σ)]

theorem same_ray_iff (m c : ℝ) {σ₀ : R} (h₀ : Positive σ₀) (σ τ : R) :
    (∃ z : ℂ, packet m c σ₀ τ = z • packet m c σ₀ σ) ↔
      cosProfile (m • -elapsed c σ τ) = 1 := by
  constructor
  · rintro ⟨z,e⟩
    have a := packet_overlap m c σ₀ τ
    rw [e,inner_smul_right,packet_overlap,mul_one] at a
    rw [a,one_smul,packet,packet] at e
    have b := add_left_cancel e
    rw [excited,excited,← state_chain m c σ₀ σ τ,
      state_commute m c σ τ σ₀ σ] at b
    have q := (state m c σ₀ σ).injective b
    rw [state_core] at q
    exact (spin_fixed_iff h₀ _).mp (embed_injective q)
  · intro h
    exact ⟨1,by rw [one_smul,packet_state,packet_state,←state_chain m c σ₀ σ τ,
      state_trivial _ _ _ _ h]⟩

/-- A coincident ray for this one packet is equivalent to exact equality
of the two propagators on every Hilbert vector. -/
theorem detects_kernel (m c : ℝ) {σ₀ : R} (h₀ : Positive σ₀) (σ τ : R) :
    (∃ z : ℂ, packet m c σ₀ τ = z • packet m c σ₀ σ) ↔
      ∀ ψ, state m c σ τ ψ = ψ := by
  constructor
  · intro e
    exact state_trivial _ _ _ _ ((same_ray_iff m c h₀ σ τ).mp e)
  · intro e
    exact ⟨1,by rw [one_smul,packet_state,packet_state,←state_chain m c σ₀ σ τ,e]⟩

#print axioms packet_solution
#print axioms packet_covariant
#print axioms packet_norm
#print axioms same_ray_iff
#print axioms detects_kernel
end ADM.Quantum.HalfFock.Oscillator.Profile
