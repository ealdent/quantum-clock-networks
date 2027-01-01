import GowdyProbeBorn

/-! # Paired measurements, independent repetitions, and shared zero offsets -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal


/-- Indices are mode, replicate number, and signal/control flag. -/
abbrev Index := ℕ × ℕ × Bool
abbrev Data := Index → ℝ

def signed (i : ℕ) (p : ℕ × Bool) : Data → ℝ :=
  (if p.2 then (1:ℝ) else -1) • Function.eval (i,p)

def pairs (m : ℕ) := Finset.range m ×ˢ (Finset.univ : Finset Bool)

/-- The physical circumference is known. The endpoint parameters are absent. -/
def contrast (i m : ℕ) : Data → ℝ :=
  (Back.period/(4*m)) • ∑ p ∈ pairs m, signed i p

theorem contrast_eq (i m : ℕ) (x : Data) :
    contrast i m x = Back.period/(4*m) *
      ∑ j ∈ Finset.range m, (x (i,j,true) - x (i,j,false)) := by
  simp only [contrast,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,pairs,Finset.sum_product,
    Fintype.sum_bool,signed,if_true,Bool.false_eq_true,if_false,one_smul,neg_one_smul,
    sub_eq_add_neg]
  rfl

/-- The offset may depend on the mode and repetition, but must agree across arms. -/
def shifted (d : ℕ → ℕ → ℝ) (x : Data) : Data := fun p => x p + d p.1 p.2.1

theorem cancel (i m : ℕ) (x : Data) (d : ℕ → ℕ → ℝ) :
    contrast i m (shifted d x) = contrast i m x := by
  simp only [contrast_eq,shifted,add_sub_add_right_eq_sub]

theorem finite_contrast (i m : ℕ) (x y : Data)
    (h : ∀ j < m, ∀ b, x (i,j,b) = y (i,j,b)) :
    contrast i m x = contrast i m y := by
  rw [contrast_eq,contrast_eq]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [h j (Finset.mem_range.mp hj),h j (Finset.mem_range.mp hj)]

theorem measurable_contrast (i m : ℕ) : Measurable (contrast i m) := by
  simp only [funext (contrast_eq i m)]
  fun_prop

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

/-- Pairwise independence within each frequency suffices. There is no
independence assumption between different frequencies. -/
structure Trials (μ : Measure Data) : Prop where
  marginal : ∀ i p, MeasurePreserving (Function.eval (i,p)) μ (law hs ha ht i p.2)
  independent : ∀ i, Pairwise fun p q : ℕ × Bool =>
    IndepFun (Function.eval (i,p)) (Function.eval (i,q)) μ

def marginal (p : Index) := law hs ha ht p.1 p.2.2

instance marginal_probability (p : Index) : IsProbabilityMeasure (marginal hs ha ht p) :=
  probability hs ha ht _ _

/-- One simultaneous probability space for all the finite experiments. -/
def experiment : Measure Data := Measure.infinitePi (marginal hs ha ht)

instance experiment_probability : IsProbabilityMeasure (experiment hs ha ht) := by
  unfold experiment
  infer_instance

theorem fresh : Trials hs ha ht (experiment hs ha ht) where
  marginal i p := measurePreserving_eval_infinitePi (marginal hs ha ht) (i,p)
  independent i := by
    have h : iIndepFun (fun p : Index => fun x : Data => x p) (experiment hs ha ht) :=
      iIndepFun_infinitePi (μ := marginal hs ha ht) (X := fun _ => id) (fun _ => measurable_id)
    exact fun p q hpq => h.indepFun (i := (i,p)) (j := (i,q))
      (fun e => hpq (congrArg Prod.snd e))

namespace Trials

variable {hs ha ht} {μ : Measure Data} (e : Trials hs ha ht μ)
include e

theorem signed_lp (i : ℕ) (p : ℕ × Bool) : MemLp (signed i p) 2 μ :=
  ((second hs ha ht i p.2).comp_measurePreserving (e.marginal i p)).const_mul _

theorem signed_indep (i : ℕ) {p q : ℕ × Bool} (h : p ≠ q) :
    IndepFun (signed i p) (signed i q) μ :=
  (e.independent i h).comp
    (φ := fun z : ℝ => (if p.2 then (1:ℝ) else -1) * z)
    (ψ := fun z : ℝ => (if q.2 then (1:ℝ) else -1) * z) (by fun_prop) (by fun_prop)

theorem signed_mean (i : ℕ) (p : ℕ × Bool) :
    (∫ x, signed i p x ∂μ) = (if p.2 then (1:ℝ) else -1) * level s a t i p.2 := by
  have h := e.marginal i p
  simp only [signed,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  rw [←(moments hs ha ht i p.2).1,←h.map_eq,integral_map h.aemeasurable
    (f := fun r : ℝ => r) (by fun_prop)]

theorem signed_variance (i : ℕ) (p : ℕ × Bool) :
    Var[signed i p; μ] = noise s a t i p.2 := by
  have h : Var[Function.eval (i,p); μ] = noise s a t i p.2 :=
    ((e.marginal i p).variance_fun_comp (f := fun x => x) (by fun_prop)).trans
      (moments hs ha ht i p.2).2
  rw [signed,variance_smul,h]
  split <;> ring

theorem contrast_lp (i m : ℕ) : MemLp (contrast i m) 2 μ :=
  (memLp_finset_sum' (f := signed i) (pairs m) (fun p _ => e.signed_lp i p)).const_mul _

theorem contrast_mean [IsProbabilityMeasure μ] (i : ℕ) {m : ℕ} (hm : 0 < m) :
    (∫ x, contrast i m x ∂μ) = target s a t i := by
  simp only [contrast,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,integral_const_mul]
  rw [integral_finset_sum _ (fun p _ => (e.signed_lp i p).integrable (by norm_num))]
  simp only [pairs,Finset.sum_product,Fintype.sum_bool,e.signed_mean,level,if_true,
    Bool.false_eq_true,if_false,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h := positive_period.ne'
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem contrast_variance [IsProbabilityMeasure μ] (i : ℕ) {m : ℕ} (hm : 0 < m) :
    Var[contrast i m; μ] = (pairPower s a t / 2 + coupling s a t i) / m := by
  rw [contrast,variance_smul,IndepFun.variance_sum (fun p _ => e.signed_lp i p)
    (fun _ _ _ _ h => e.signed_indep i h)]
  simp only [pairs,Finset.sum_product,Fintype.sum_bool,e.signed_variance,noise,if_true,
    Bool.false_eq_true,if_false,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h := positive_period.ne'
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem shot_bound [IsProbabilityMeasure μ] (i : ℕ) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε ≤ |contrast i m x - target s a t i|} ≤
    ENNReal.ofReal ((pairPower s a t / 2 + coupling s a t i) / m / ε^2) := by
  have h := meas_ge_le_variance_div_sq (e.contrast_lp i m) hε
  rw [e.contrast_mean i hm,e.contrast_variance i hm] at h
  exact h

end Trials

#print axioms cancel
#print axioms finite_contrast
#print axioms fresh
#print axioms Trials.contrast_mean
#print axioms Trials.contrast_variance
#print axioms Trials.shot_bound
end ADM.Gowdy.Operator.Probe
