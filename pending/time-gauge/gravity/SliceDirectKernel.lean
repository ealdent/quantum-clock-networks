import SliceDirectKernelBase

/-! The marked-component physical quotient for the continuum bundle. -/

noncomputable section
namespace ADM.Slice.Direct
open MeasureTheory Filter
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {b : Bundle} {S : Finset X} {h : ℝ} {A D : Surface}

/-- Every constant Hilbert-valued section solves the constraints, even if
the generator normalization is zero. -/
theorem Solution.constant (b : Bundle) (S : Finset X) (h : ℝ) (ψ : Shift.H) :
    Solution h (⟨fun _ => ψ,full_const b S ψ⟩ : ↥(full b S)) := by
  let ht := Symbolic.const b S 1
  let z : ↥(bundleCore b S).D := ⟨ht.tensor ψ,ht.in_core ψ⟩
  have he : (bundleCore b S).rep z = (⟨fun _ => ψ,full_const b S ψ⟩ : ↥(full b S)) := by
    refine Subtype.ext (funext fun A => Lp.ext ?_)
    filter_upwards [(bundleCore b S).rep_ae z A] with r hr using hr.trans (mul_one _)
  rw [← he,solution_rep_iff]
  exact Eventually.of_forall fun r =>
    ADM.Slice.Solution.constant (b.chart r) S h (ψ r * (1 : ℂ))

def solutions (b : Bundle) (S : Finset X) (h : ℝ) : Submodule ℂ ↥(full b S) where
  carrier := {Ψ | Solution h Ψ}
  zero_mem' := fun {_ _} _ _ => map_zero _
  add_mem' {x y} hx hy := fun {_ _} hn hb => by rw [map_add,hx hn hb,hy hn hb,add_zero]
  smul_mem' c _ hx := fun {_ _} hn hb => by rw [map_smul,hx hn hb,smul_zero]

def evaluate (b : Bundle) (S : Finset X) (h : ℝ) (A : Surface) :
    ↥(solutions b S h) →ₗ[ℂ] Shift.H where
  toFun Ψ := Ψ.val.val A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_onto (b : Bundle) (S : Finset X) (h : ℝ) (A : Surface) :
    Function.Surjective (evaluate b S h A) :=
  fun ψ => ⟨⟨⟨fun _ => ψ,full_const b S ψ⟩,Solution.constant b S h ψ⟩,rfl⟩

theorem evaluate_same (hh : h ≠ 0) (hc : Connected b.patch S A D) :
    evaluate b S h A = evaluate b S h D := by
  exact LinearMap.ext fun Ψ => (Solution.iff_connected (Ψ := Ψ.val) hh).mp Ψ.property hc

/-- Quotient of simultaneous solutions by equality on the marked component. -/
def physical (b : Bundle) (S : Finset X) (h : ℝ) (A : Surface) :=
  LinearMap.quotKerEquivOfSurjective (R := ℂ) (M := ↥(solutions b S h)) (M₂ := Shift.H)
    (evaluate b S h A) (evaluate_onto b S h A)

theorem physical_apply (Ψ : ↥(solutions b S h)) (A : Surface) :
    physical b S h A (Submodule.Quotient.mk Ψ) = Ψ.val.val A := rfl

theorem null_on_component (hh : h ≠ 0) (Ψ : ↥(solutions b S h)) :
    Ψ ∈ LinearMap.ker (evaluate b S h A) ↔
      ∀ D, Connected b.patch S A D → Ψ.val.val D = 0 := by
  change Ψ.val.val A = 0 ↔ _
  exact ⟨fun he _ hd =>
    ((Solution.iff_connected (Ψ := Ψ.val) hh).mp Ψ.property hd).symm.trans he,
    fun he => he A (.refl A)⟩

#print axioms Solution.constant
#print axioms evaluate_onto
#print axioms evaluate_same
#print axioms physical
#print axioms physical_apply
#print axioms null_on_component

end ADM.Slice.Direct
