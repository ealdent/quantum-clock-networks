import SliceDressedDeriv

/-! # The differential expression of every dressed generator -/
noncomputable section
namespace ADM.Slice.Dressed
open Quantum.TorusUnitary (Path)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f : Frame} {S : Finset X} {R R₀ d : Surface} {U W : Surface → Surface}
  {A : Path E} {h : ℝ} {T : Surface → ℝ}

attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {τ : ℝ} {x : X}

private theorem sign (A : Path E) (hh : h ≠ 0) (t : ℝ) (z : E) :
    (-Complex.I * (h:ℂ)) • A.generator h⁻¹ t z = -(A.H t z) := by
  rw [neg_mul, neg_smul, mul_comm, mul_smul, A.generator_equation,
    Complex.ofReal_inv, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh), one_smul]

/-- The derivative is the ordinary strong derivative of the dressed section
itself. The sign of the added Hamiltonian follows from the sign of U'. -/
theorem gen_formula (hh : h ≠ 0) (hu : Direction f S U)
    (Ψ : ↥(space A h T f S)) (hg : Good f S R)
    (ht : HasDerivAt (fun z => T (line R (U R) z)) τ 0) :
    (gen A h T hu Ψ).val R =
      (-Complex.I * (h:ℂ)) • vary Ψ.val R (U R) + τ • A.H (T R) (Ψ.val R) := by
  have hv : vary Ψ.val R (U R) = _ := (line_derivative Ψ hg (hu.regular hg) ht).deriv
  change A.U h⁻¹ 0 (T R)
    ((-Complex.I * (h:ℂ)) • delta f S U ((dress A h T f S).symm Ψ).val R) = _
  rw [delta_at hg, map_smul, hv, smul_add, smul_comm (-Complex.I * (h:ℂ)) τ,
    sign A hh, smul_neg, add_comm (-_), add_assoc, neg_add_cancel, add_zero]

theorem gen_event (hh : h ≠ 0) (hu : Direction f S U)
    (Ψ : ↥(space A h (event x) f S)) (hg : Good f S R) :
    (gen A h (event x) hu Ψ).val R =
      (-Complex.I * (h:ℂ)) • vary Ψ.val R (U R) + (U R x).1 • A.H (R x).1 (Ψ.val R) :=
  gen_formula hh hu Ψ hg (event_line x R (U R))

/-- This is a local differential characterization of the entire joint
kernel on the transported domain, including all regular directions. -/
theorem event_iff (hh : h ≠ 0) (Ψ : ↥(space A h (event x) f S)) :
    Solves Ψ ↔ ∀ {R d : Surface}, Good f S R → Regular S V d →
      (-Complex.I * (h:ℂ)) • vary Ψ.val R d + (d x).1 • A.H (R x).1 (Ψ.val R) = 0 := by
  constructor
  · intro hs R d hg hd
    rw [← gen_event hh (Direction.const f hd) Ψ hg]
    have hv := Solution.annihilate ((solves_iff Ψ).mp hs) hh hg hd
    change A.U h⁻¹ 0 (event x R)
      ((-Complex.I * (h:ℂ)) • delta f S (fun _ => d)
        ((dress A h (event x) f S).symm Ψ).val R) = 0
    rw [delta_at hg, hv, smul_zero, map_zero]
  intro hall N B hn hb
  apply Subtype.ext
  funext R
  have hu := Direction.deform f hn hb
  by_cases hg : Good f S R
  · exact (gen_event hh hu Ψ hg).trans (hall hg (hu.regular hg))
  exact gen_off hu Ψ hg

#print axioms gen_formula
#print axioms gen_event
#print axioms event_iff

end ADM.Slice.Dressed
