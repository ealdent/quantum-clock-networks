import LapseOneClamp

/-! # Finite polynomial moments of a bounded real field -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b d : Ω → ℝ} {f g u v : ℝ → ℝ}

def weighted (a b : Ω → ℝ) (k : ℕ) (f : ℝ → ℝ) (z : Ω) :=
  (a z)^k * f (a z) * b z

def moment (μ : Measure Ω) (a b : Ω → ℝ) (k : ℕ) (f : ℝ → ℝ) :=
  ∫ z, weighted a b k f z ∂μ

structure Variable (a : Ω → ℝ) : Prop where
  meas : Measurable a
  bound : ∀ z, |a z| ≤ 1


def Defined (μ : Measure Ω) (a b : Ω → ℝ) (f : ℝ → ℝ) :=
  ∀ k : ℕ, Integrable (weighted a b k f) μ

theorem Variable.powers (ha : Variable a) (hb : Integrable b μ) (c : ℝ) :
    Defined μ a b (fun _ => c) := by
  intro k
  refine (hb.const_mul c).mono
    ((((ha.meas.pow_const k).mul measurable_const).aestronglyMeasurable).mul hb.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [weighted,mul_assoc,norm_mul,Real.norm_eq_abs,abs_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (ha.bound z))

theorem Defined.add (hf : Defined μ a b f) (hg : Defined μ a b g) :
    Defined μ a b (fun x => f x + g x) := by
  intro k
  unfold weighted
  simpa only [weighted,Pi.add_def,mul_add,add_mul] using (hf k).add (hg k)

omit [MeasurableSpace Ω] in
theorem weighted_shift (a b : Ω → ℝ) (k : ℕ) (f : ℝ → ℝ) :
    weighted a b k (fun x => x * f x) = weighted a b (k+1) f := by
  ext z
  simp only [weighted,pow_succ,mul_assoc]

theorem Defined.shift (hf : Defined μ a b f) : Defined μ a b (fun x => x * f x) := by
  intro k
  rw [weighted_shift]
  exact hf _

theorem Poly.defined (h : Poly f g) (ha : Variable a) (hb : Integrable b μ) :
    Defined μ a b f ∧ Defined μ a b g := by
  induction h with
  | const t => exact ⟨ha.powers hb t,ha.powers hb 0⟩
  | add _ _ h₁ h₂ => exact ⟨h₁.1.add h₂.1,h₁.2.add h₂.2⟩
  | shift _ h => exact ⟨h.1.shift,h.1.add h.2.shift⟩

theorem moment_add (hf : Defined μ a b f) (hg : Defined μ a b g) (k : ℕ) :
    moment μ a b k (fun x => f x + g x) = moment μ a b k f + moment μ a b k g := by
  simp only [moment,weighted,mul_add,add_mul]
  exact integral_add (hf k) (hg k)

theorem moment_shift (μ : Measure Ω) (a b : Ω → ℝ) (k : ℕ) (f : ℝ → ℝ) :
    moment μ a b k (fun x => x * f x) = moment μ a b (k+1) f := by
  rw [moment,weighted_shift,moment]
#print axioms Variable.powers
#print axioms Defined.add
#print axioms weighted_shift
#print axioms Defined.shift
#print axioms Poly.defined
#print axioms moment_add
#print axioms moment_shift

end ADM.LapseShell.One
