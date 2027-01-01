import ResponseNested

/-! # Pointwise limits of finite weighted sums and their first coefficients -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology

def Reaches (f : ℝ → Op) (A : Op) :=
  ∀ (p : Wave) (z : Q), Tendsto (fun t => (f t p).val z) atTop (𝓝 ((A p).val z))

variable {A B : Op} {f g : ℝ → Op} {δ d : ℝ}

theorem Reaches.add (h : Reaches f A) (k : Reaches g B) :
    Reaches (fun t => f t + g t) (A+B) :=
  fun p z => (h p z).add (k p z)

theorem Reaches.constant (A : Op) : Reaches (fun _ => A) A :=
  fun _ _ => tendsto_const_nhds

theorem Reaches.of_sub (h : Reaches (fun t => f t - A) 0) : Reaches f A := by
  intro p z
  have k : Tendsto (fun t => (f t p).val z - (A p).val z) atTop (𝓝 0) := h p z
  simpa only [sub_add_cancel,zero_add] using k.add_const ((A p).val z)

theorem ex_decay (h : d < 0) : Tendsto (fun t => ex (d*t)) atTop (𝓝 0) := by
  have e : Tendsto (fun t : ℝ => Real.exp (d*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)
  simpa only [Function.comp_def,Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp e

theorem Reaches.decay (h : d < 0) (A : Op) :
    Reaches (fun t => ex (d*t) • A) 0 := by
  intro p z
  have k : Tendsto (fun t => ex (d*t) * (A p).val z) atTop (𝓝 0) := by
    simpa only [zero_mul] using (ex_decay h).mul_const ((A p).val z)
  exact k

/-- Negative exponents are allowed in this intermediate expansion.
Every positive lower bound gives decay on the full test domain. -/
inductive Series (δ : ℝ) : (ℝ → Op) → Prop
  | term (A : Op) (d : ℝ) (h : δ ≤ d) : Series δ (fun t => ex (-d*t) • A)
  | zero : Series δ (fun _ => 0)
  | add {f g} (hf : Series δ f) (hg : Series δ g) : Series δ (fun t => f t + g t)

theorem Error.series (h : Error δ f) : Series δ f := by
  induction h with
  | @term n A d _ hd => exact .term A d (by linarith [Nat.cast_nonneg (α := ℝ) n])
  | zero => exact .zero
  | add _ _ j k => exact .add j k

theorem Series.limit (h : Series δ f) (p : 0 < δ) : Reaches f 0 := by
  induction h with
  | term A d hd => exact Reaches.decay (by linarith : -d < 0) A
  | zero => exact Reaches.constant 0
  | add _ _ j k => simpa only [zero_add] using j.add k

theorem Series.first (h : Series δ f) :
    ∃ B : Op, Reaches (fun t => ex (δ*t) • f t) B := by
  induction h with
  | term A d hd =>
    simp only [smul_smul,product_ex]
    rcases hd.eq_or_lt with e|e
    · simp only [e,add_neg_cancel,zero_mul,ex_zero,one_smul]
      exact ⟨_,Reaches.constant A⟩
    · exact ⟨0,Reaches.decay (by linarith : δ + -d < 0) A⟩
  | zero =>
    simp only [smul_zero]
    exact ⟨_,Reaches.constant 0⟩
  | add _ _ j k =>
    obtain ⟨C,hC⟩ := j
    obtain ⟨D,hD⟩ := k
    simp only [smul_add]
    exact ⟨_,hC.add hD⟩

#print axioms Reaches.of_sub
#print axioms ex_decay
#print axioms Error.series
#print axioms Series.limit
#print axioms Series.first

end ADM.Quantum.Response
