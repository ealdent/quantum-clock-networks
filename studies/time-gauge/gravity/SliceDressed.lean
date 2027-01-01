import SliceDressedEquation
import SlicePhysical
import SliceReferenceRule

/-! # The transport criterion and unchanged spatial principal symbols -/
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

/-- On the transported space the finite and infinitesimal constraints are
equivalent. No differentiability assumption on T is needed for this equivalence. -/
theorem transport_iff (hh : h ≠ 0) (Ψ : ↥(space A h T f S)) :
    Solves Ψ ↔ ∀ {R₀ R}, Connected f S R₀ R →
      Ψ.val R = A.U h⁻¹ (T R₀) (T R) (Ψ.val R₀) := by
  refine ⟨fun hs _ _ hc => hs.transport hh hc, ?_⟩
  intro ht
  apply (solves_iff Ψ).mpr
  apply (Solution.iff_connected hh).mpr
  intro R₀ R hc
  rw [undress_apply, undress_apply, ht hc, A.U_cocycle]

open scoped Classical
open Pair
variable {p : Surface → ℂ} {x y : X} {N : X → ℝ}

/-- Every scalar multiplier on the original common domain is a multiplier
on the transported one. No spatial derivative of the propagator enters. -/
theorem stable (A : Path E) (h : ℝ) (T : Surface → ℝ)
    (hp : Symbol.Stable (domain f S E) p) : Symbol.Stable (space A h T f S) p := by
  intro Ψ
  obtain ⟨Φ,rfl⟩ := (dress A h T f S).surjective Ψ
  refine Submodule.mem_map.mpr ⟨_,hp Φ,?_⟩
  funext R
  exact map_smul (A.U h⁻¹ 0 (T R)) (p R) (Φ.val R)

theorem mult_dress (hp : Symbol.Stable (domain f S E) p) (Φ : ↥(domain f S E)) :
    Symbol.mult (stable A h T hp) (dress A h T f S Φ) =
      dress A h T f S (Symbol.mult hp Φ) := by
  apply Subtype.ext
  funext R
  exact (map_smul (A.U h⁻¹ 0 (T R)) (p R) (Φ.val R)).symm

theorem exact_symbol (A : Path E) (h : ℝ) (T : Surface → ℝ)
    (hu : Direction f S U) (R₀ : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ) :
    Symbol.Leibniz (gen A h T hu) (stable A h T (stable_coord f E R₀ hx l))
      (fun R => principalValue f S (-Complex.I * (h:ℂ)) U x l R • (1 : Module.End ℂ E)) := by
  intro R Ψ
  obtain ⟨Φ,rfl⟩ := (dress A h T f S).surjective Ψ
  rw [mult_dress (stable_coord f E R₀ hx l),gen_dress,gen_dress,dress_apply,dress_apply,dress_apply,
    generator,Slice.exact_symbol E hu _ R₀ hx l R Φ,map_add,map_smul]
  exact congrArg (_ + ·) (map_smul (A.U h⁻¹ 0 (T R)) _ (Φ.val R))

theorem first_order (A : Path E) (h : ℝ) (T : Surface → ℝ)
    (hu : Direction f S U) (R₀ : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ)
    (hp : Symbol.Stable (space A h T f S) p) :
    Symbol.FirstOrder (gen A h T hu)
      (Symbol.mult (stable A h T (stable_coord f E R₀ hx l))) (Symbol.mult hp) :=
  (exact_symbol A h T hu R₀ hx l).first hp

theorem leibniz (A : Path E) (h : ℝ) (T : Surface → ℝ) (f : Frame)
    (hn : Regular S ℝ N) (R₀ : Surface) (hx : x ∈ S) (i : TiltIndex) :
    Symbol.Leibniz (gen A h T (Direction.deform f hn (regular_zero S)))
      (stable A h T (stable_coord f E R₀ hx (component i)))
      (fun R => Symbol.coefficient h N x (Dual.normal f E S R x i).toLinearMap) := by
  intro R Ψ
  rw [exact_symbol A h T _ R₀ hx (component i) R Ψ]
  congr 1
  by_cases hg : Good f S R
  · simp [principalValue,Dual.normal,hg,deform,Symbol.coefficient,← Complex.coe_smul,
      mul_smul,Complex.ofReal_mul]
  · simp [principalValue,Dual.normal,hg,Symbol.coefficient]

/-- The two-point normal rules hold for the same operators that transport
the Hilbert data, with the normal of the prescribed reference frame. -/
theorem rule (A : Path E) (h : ℝ) (T : Surface → ℝ) (f : Frame)
    (hn : Regular S ℝ N) (R₀ : Surface) (hx : x ∈ S) (hy : y ∈ S) (i j : TiltIndex) :
    Symbol.Rule (gen A h T (Direction.deform f hn (regular_zero S)))
      (stable A h T (stable_coord f E R₀ hx (component i)))
      (stable A h T (stable_coord f E R₀ hy (component j))) h N x y
      (fun R => (Dual.normal f E S R x i).toLinearMap)
      (fun R => (Dual.normal f E S R y j).toLinearMap) :=
  ⟨leibniz A h T f hn R₀ hx i,leibniz A h T f hn R₀ hy j⟩

#print axioms transport_iff
#print axioms stable
#print axioms exact_symbol
#print axioms first_order
#print axioms rule

end ADM.Slice.Dressed
