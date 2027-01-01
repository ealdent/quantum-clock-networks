import SliceShiftMultiplier
import SliceReference

/-! Encoded surface families and the componentwise Hilbert-space lift. -/

noncomputable section
namespace ADM.Slice.Direct
open MeasureTheory TopologicalSpace

/-- All surface evaluations use one second-countable parameter space. The
parameter function need not be continuous or even measurable. -/
def Encoded (z : ℝ → Surface → ℂ) : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : SecondCountableTopology P)
    (p : ℝ → P) (g : Surface → P → ℂ),
    (∀ A, Continuous (g A)) ∧ ∀ r A, z r A = g A (p r)

theorem Encoded.add {z w : ℝ → Surface → ℂ} (hz : Encoded z) (hw : Encoded w) :
    Encoded (z+w) := by
  obtain ⟨P,_,_,p,g,hg,ez⟩ := hz
  obtain ⟨Q,_,_,q,f,hf,ew⟩ := hw
  refine ⟨P × Q,inferInstance,inferInstance,fun r => (p r,q r),
    fun A u => g A u.1 + f A u.2,?_,?_⟩
  · exact fun A => ((hg A).comp continuous_fst).add ((hf A).comp continuous_snd)
  · exact fun r A => congrArg₂ (· + ·) (ez r A) (ew r A)

theorem Encoded.smul {z : ℝ → Surface → ℂ} (hz : Encoded z) (c : ℂ) :
    Encoded (c • z) := by
  obtain ⟨P,_,_,p,g,hg,ez⟩ := hz
  refine ⟨P,inferInstance,inferInstance,p,fun A u => c * g A u,?_,?_⟩
  · exact fun A => continuous_const.mul (hg A)
  · exact fun r A => congrArg (c * ·) (ez r A)

/-- Each surface gives an ordinary square-integrable scalar function. -/
def raw : Submodule ℂ (ℝ → Surface → ℂ) where
  carrier := {z | Encoded z ∧ ∀ A : Surface, MemLp (fun r => z r A) 2 (volume : Measure ℝ)}
  zero_mem' := by
    exact ⟨⟨ℝ,inferInstance,inferInstance,id,fun _ _ => 0,fun _ => continuous_const,
      fun _ _ => rfl⟩,fun _ => MemLp.zero⟩
  add_mem' := fun hz hw => ⟨hz.1.add hw.1,fun A => (hz.2 A).add (hw.2 A)⟩
  smul_mem' := fun c _ hz => ⟨hz.1.smul c,fun A => (hz.2 A).const_smul c⟩

theorem mem_raw {z : ℝ → Surface → ℂ} :
    z ∈ raw ↔ Encoded z ∧ ∀ A : Surface, MemLp (fun r => z r A) 2 (volume : Measure ℝ) :=
  Iff.rfl

def lift : ↥raw →ₗ[ℂ] (Surface → Shift.H) where
  toFun z A := ((mem_raw.mp z.property).2 A).toLp (fun r => z.val r A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_ae (z : ↥raw) (A : Surface) :
    ⇑(lift z A) =ᵐ[volume] fun r => z.val r A :=
  ((mem_raw.mp z.property).2 A).coeFn_toLp

#print axioms lift
#print axioms lift_ae

end ADM.Slice.Direct
