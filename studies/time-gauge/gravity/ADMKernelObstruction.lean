import JointKernel
import ADMQuantumAlgebra
import ADMVolumeSpatial

/-! # Two lapse constraints already exclude polynomial physical states

The spatial deformation of one smeared volume has a definite sign on
the full configuration space. Through the normal commutator it rules
out simultaneous criticality of the two potentials. This supplies the
missing hypothesis of the order argument, with no condition on the
cosmological constant or scalar self-interaction.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler FieldTest
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

variable (u : Interaction) (Λ : ℝ) (N f : R)

def responseLinear (z : Q) (w : Fields J) : Module.End ℝ (Fields J) :=
  let B := Symbol.dALinear (g z) N (unpack (project region.flip w))
  packLinear.comp ((B.restrictScalars ℝ).comp unpackLinear)

private theorem response_apply (z : Q) (w r : Fields J) :
    responseLinear N z w r = pack (Symbol.dA (g z) N
      (unpack (project region.flip w)) (unpack r)) := by
  simp only [responseLinear, LinearMap.comp_apply, packLinear_apply,
    unpackLinear_apply, LinearMap.restrictScalars_apply, Symbol.dALinear, LinearMap.mk₂_apply]

theorem differential : (normal u Λ N).Differential := by
  intro z w
  refine ⟨responseLinear N z w, fun p r => ?_⟩
  change pairing p ((kernel N).dA z w r) = pairing p (responseLinear N z w r)
  rw [kernel_dA, response_apply]

def lapsePair (f : R) (i : Bool) := if i then f else (1 : R)

theorem detects {x : Point} (hf : gradientAt f x ≠ 0) :
    Calculus.Detects (fun i => normal u Λ (lapsePair f i)) := by
  intro z
  have e := cross u Λ 1 f z (smearedVolume f)
  have s := deform_strict f z hf
  rw [(deform 1 f).value] at s
  let p := region.mom z (smearedVolume f)
  have h : 2 * (pairing (region.mom z (potentialDensity u Λ 1)) ((kernel f).A z p) -
    pairing (region.mom z (potentialDensity u Λ f)) ((kernel 1).A z p)) < 0 :=
    lt_of_eq_of_lt e s
  by_cases h₁ : pairing (region.mom z (potentialDensity u Λ 1)) ((kernel f).A z p) = 0
  · refine ⟨true, (kernel 1).A z p, ?_⟩
    change pairing (region.mom z (potentialDensity u Λ f)) ((kernel 1).A z p) ≠ 0
    intro h₂
    rw [h₁, h₂, sub_zero, mul_zero] at h
    exact h.false
  · exact ⟨false, (kernel f).A z p, h₁⟩

theorem no_common_eigen {x : Point} (hf : gradientAt f x ≠ 0)
    (ψ : Wave) (r s : ℂ)
    (h : H u Λ 1 ψ = r • ψ) (k : H u Λ f ψ = s • ψ) : ψ = 0 := by
  apply region.locality.no_eigen _ (fun i => differential u Λ (lapsePair f i))
    (detects u Λ f hf) (r := fun i => if i then s else r)
  intro i
  cases i
  · exact h
  · exact k

theorem two_lapses {x : Point} (hf : gradientAt f x ≠ 0)
    (ψ : Wave) (h : H u Λ 1 ψ = 0) (k : H u Λ f ψ = 0) : ψ = 0 :=
  no_common_eigen u Λ f hf ψ 0 0 (h.trans (zero_smul _ _).symm) (k.trans (zero_smul _ _).symm)

theorem joint_kernel (ψ : Wave) :
    (∀ n, H u Λ n ψ = 0) ↔ ψ = 0 := by
  constructor
  · exact fun h => two_lapses u Λ (sn 0) sine_gradient ψ (h 1) (h _)
  · rintro rfl n
    exact map_zero _

theorem no_finite_sector {x : Point} (hf : gradientAt f x ≠ 0)
    (W : Submodule ℂ Wave) (hw : FiniteDimensional ℂ W)
    (h : ∀ ψ ∈ W, H u Λ 1 ψ ∈ W) (k : ∀ ψ ∈ W, H u Λ f ψ ∈ W) : W = ⊥ := by
  apply region.locality.no_finite_invariant _ (fun i => differential u Λ (lapsePair f i))
    (detects u Λ f hf) W (W.fg_iff_finiteDimensional.mpr hw)
  intro i
  cases i
  · exact h
  · exact k


/-- Even restricting to strictly positive lapses leaves the zero kernel. -/
theorem positive_lapses (ψ : Wave)
    (h : ∀ n : R, (∀ x, 0 < eval x n) → H u Λ n ψ = 0) : ψ = 0 := by
  have hg : gradientAt (2 + sn 0) 0 ≠ 0 := by
    intro he
    have e := congrFun he 0
    simp [gradientAt, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, d_sn] at e
  apply two_lapses u Λ _ hg
  · exact h 1 (by intro x; rw [map_one]; exact zero_lt_one)
  · apply h
    intro x
    rw [map_add, map_ofNat, sn_eval]
    linarith [Real.neg_one_le_sin (x 0)]

#print axioms differential
#print axioms detects
#print axioms no_common_eigen
#print axioms joint_kernel
#print axioms no_finite_sector
#print axioms positive_lapses
end ADM.Quantum
