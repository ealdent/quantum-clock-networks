import Typical
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- The theorem `typical` would say nothing if no universe met its conditions. Here is one, in any space of states with infinitely many dimensions. -/
namespace Occurs
open Typical Filter
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {e : J}

/-- The energy operator: one for the state `e`, zero for all states at right angles to it. The symmetry turns the part along `e` by a phase. -/
def lift (e : J) : J →ₗ[ℂ] J := LinearMap.toSpanSingleton ℂ J e ∘ₗ innerₛₗ ℂ e

theorem lift_apply (x : J) : lift e x = ⟪e, x⟫_ℂ • e := rfl

noncomputable def z (t : ℝ) : ℂ := Complex.exp (-Complex.I * t)

theorem z_add (s t : ℝ) : z (s + t) = z s * z t := by unfold z; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem z_conj (t : ℝ) : starRingEnd ℂ (z t) * z t = 1 := by
  unfold z; rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, show -(-Complex.I) * (t : ℂ) + -Complex.I * t = 0 by ring, Complex.exp_zero]

noncomputable def turn (h : ‖e‖ = 1) (t : ℝ) : J →ₗᵢ[ℂ] J :=
  LinearMap.isometryOfInner (LinearMap.id + (z t - 1) • lift e) fun x y => by
    have ee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h]; simp
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, lift_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_conj_symm, ee, map_sub, map_one]
    linear_combination ⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ * z_conj t

theorem turn_apply (h : ‖e‖ = 1) (t : ℝ) (x : J) : turn h t x = x + (z t - 1) • ⟪e, x⟫_ℂ • e := rfl

/-- A linear map to the numbers that is not continuous and does not see the first of infinitely many states at right angles to each other. -/
theorem long {b : ℕ → J} (o : Orthonormal ℂ b) : ∃ ψ : J →ₗ[ℂ] ℂ, ψ (b 0) = 0 ∧ ¬Continuous ψ := by
  let B := Module.Basis.span o.linearIndependent
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (B.constr ℂ (fun n : ℕ => (n : ℂ)))
  have at_b : ∀ n, ψ (b n) = n := fun n => by
    have a : ((B n : _) : J) = b n := Module.Basis.span_apply o.linearIndependent n
    have := LinearMap.congr_fun hψ (B n)
    rw [B.constr_basis] at this
    rw [← a]; exact this
  refine ⟨ψ, by rw [at_b, Nat.cast_zero], fun c => ?_⟩
  let Ψ : J →L[ℂ] ℂ := ⟨ψ, c⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖Ψ‖
  have := Ψ.le_opNorm (b n)
  rw [o.1 n, mul_one, show Ψ (b n) = n from at_b n, Complex.norm_natCast] at this
  linarith

/-- **There is such a universe**, in every space of states with infinitely many dimensions. By `typical` almost every question in it sees time. -/
theorem occurs {b : ℕ → J} (o : Orthonormal ℂ b) : ∃ (V : ℝ → J →ₗᵢ[ℂ] J) (H : J →ₗ[ℂ] J) (ψ : J →ₗ[ℂ] ℂ), World V LinearIsometry.id (fun t => V t) H ψ ∧ ¬Continuous ψ ∧ ∀ μ : ℂ, ∃ x, H x ≠ μ • x := by
  obtain ⟨ψ, h0, hψ⟩ := long o
  have h := o.1 0
  have ee : ⟪b 0, b 0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h]; simp
  have dz : HasDerivAt z (-Complex.I) 0 := by
    have a : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) 0 := by simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (-Complex.I)
    exact (show HasDerivAt z _ 0 from a.cexp).congr_deriv (by simp)
  have cz : Continuous z := by unfold z; fun_prop
  refine ⟨turn h, lift (b 0), ψ, ⟨fun x => ?_, fun s t x => ?_, fun x => ?_, fun x => ?_, fun t x => rfl, fun t x => ?_⟩, hψ, fun μ => ?_⟩
  · rw [turn_apply]; simp [z]
  · rw [turn_apply, turn_apply, turn_apply, z_add]
    simp only [inner_add_right, inner_smul_right, ee, smul_smul, add_assoc, ← add_smul]
    congr 2; ring
  · simp only [turn_apply]; exact continuous_const.add ((cz.sub continuous_const).smul continuous_const)
  · have := ((dz.sub_const 1).smul_const (⟪b 0, x⟫_ℂ • b 0)).const_add x
    exact this
  · rw [turn_apply, map_add, map_smul, map_smul, h0, smul_zero, smul_zero, add_zero]
  · by_cases m : μ = 0
    · refine ⟨b 0, ?_⟩
      rw [lift_apply, ee, one_smul, m, zero_smul]; exact o.ne_zero 0
    · refine ⟨b 1, ?_⟩
      rw [lift_apply, o.2 (by decide), zero_smul]
      exact (smul_ne_zero m (o.ne_zero 1)).symm

#print axioms long
#print axioms occurs
end Occurs
