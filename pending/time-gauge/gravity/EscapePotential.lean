import EscapeSlice

/-! # Stationary zeroes of the effective scalar interaction
The lapse is arbitrary. Metric variations are included in the
stationarity required of the volume-weighted interaction.
-/
noncomputable section
namespace ADM.Quantum.Escape
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

private theorem flat_ricci (f : R) : ricci chart (g (flat f)).G = 0 := by
  have e : (g (flat f)).G = 0 := by
    change levi chart delta (g (flat f)).b = 0
    funext i j k
    simp [levi, firstKind, delta, apply_ite]
  rw [e]
  funext i j
  simp [ricci, jac, dT, trace, diag, slice, zero_act, Finset.sum_apply]

theorem U_base (c : ℝ) (N : R) : region.calculus.value (base c) (U N) = 0 := by
  have e : outer (0 : Vec R) 0 = 0 := by funext i j; simp [outer]
  rw [U,value_potential]
  simp only [Metric.potential, Metric.H, Metric.energy, Metric.kinetic, Metric.tau, Metric.ric,
    Metric.normGrad, minimal, State.rest, Interaction.state, Interaction.const, base, flat_phi,
    flat_ricci, grad_const, e, ADM.pair_zero, ADM.zero_pair]
  simp [constR]

def effective (u : Interaction) (Λ : ℝ) : Interaction := u.plus (Interaction.const (2*Λ))

def Stationary (B : Set ℝ) (u : Interaction) (Λ : ℝ) : Prop :=
  ∀ c ∈ B, ∀ z, phi z = constR R c →
    region.read z (effective u Λ).val = 0 ∧ region.read z (effective u Λ).slope = 0

theorem Stationary.critical {B : Set ℝ} {u : Interaction} {Λ : ℝ} (h : Stationary B u Λ)
    (N : R) : Critical B (smearedVolume N * (effective u Λ).val) := by
  intro c hc z hz
  obtain ⟨h₁,h₂⟩ := h c hc z hz
  apply region.calculus.separates
  intro v
  change pairing (region.mom z _) v = 0
  rw [← region.euler,Region.velocity_mul,(effective u Λ).field,h₁,h₂]
  simp

theorem compensated (Λ : ℝ) : Stationary Set.univ (Interaction.const (-2*Λ)) Λ := by
  intro c _ z _
  simp [effective,Interaction.plus,Interaction.const,constR]

theorem free : Stationary Set.univ (Interaction.const 0) 0 := by
  simpa using compensated 0

theorem quartic (m k : ℝ) : Stationary {0} (Interaction.quartic m k) 0 := by
  intro c hc z hz
  rw [Set.mem_singleton_iff] at hc
  subst c
  simp [effective,Interaction.quartic,Interaction.plus,Interaction.product,Interaction.const,
    Interaction.variableField,read_scalar,hz,constR]

theorem scalar_level (B : Set ℝ) : Level B scalar := by
  intro c _ z hz
  change avg (region.read z scalar) = avg (region.read (base c) scalar)
  rw [read_scalar,hz,read_scalar]
  rfl

theorem scalar_value (c : ℝ) : region.calculus.value (base c) scalar = c := by
  change avg (region.read (base c) scalar) = _
  rw [read_scalar]
  change avg (constR R c) = _
  have e : constR R c = c • (1:R) := by rw [Algebra.smul_def,mul_one]; rfl
  rw [e,map_smul,avg_one,smul_eq_mul,mul_one]

theorem scalar_eigen : Eigen scalar 0 := by
  unfold Eigen
  rw [scaleAt_label,zero_smul]
  apply Subtype.ext
  funext z
  rw [ofLabel_eval,metricDilation.value]
  change pairing (region.mom z scalar) (metricDilation.X z) = 0
  rw [← region.euler,dilation_scalar,map_zero]

#print axioms U_base
#print axioms Stationary.critical
#print axioms free
#print axioms quartic
#print axioms scalar_value
#print axioms scalar_eigen
end ADM.Quantum.Escape
