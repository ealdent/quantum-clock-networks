import TorusCanonicalShearGateMotor

/-! # A finite query program independent of the sampled observable's values -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.GroupLaw (kick_zero kick_add phase_deriv kick_bound)
open ADM.Slice.Pair (Op)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {S T : Op E} {H M t : ℝ}
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Gate Ports coin coin_norm hadamard parallel)
variable {z : ℂ}

variable {P Q : Op E}


/-- Ordinary balanced splitter before opposite pulses, then undo the splitter. -/
def inPhase (f : ℝ → E → E) (t : ℝ) : Ports E → Ports E :=
  dual (z:=1) norm_one (f t) (f (-t))

/-- Same operation in the quadrature shifted by minus π/2. -/
def quadrature (g : ℝ → E → E) (l t : ℝ) : Ports E → Ports E :=
  dual (z:= -Complex.I) (by simp) (g (t*(l/2))) (g (-(t*(l/2))))

def cycle (f g : ℝ → E → E) (l t : ℝ) : Ports E → Ports E :=
  inPhase f t ∘ quadrature g l t ∘ inPhase f (-t) ∘ quadrature g l (-t)

def program (f g : ℝ → E → E) (l : ℝ) (n : ℕ) : Ports E → Ports E :=
  (cycle f g l (n:ℝ)⁻¹)^[n^2]

def simulation (P Q : Op E) (l : ℝ) (n : ℕ) : Op (Ports E) :=
  train (flip 1 P) (lever Q l) n

theorem simulation_unit (P Q : Op E) (l : ℝ) (n : ℕ) :
    simulation P Q l n ∈ unitary (Op (Ports E)) :=
  train_unit (flip_sa _ _) (lever_sa _ _) n

theorem cycle_eq (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (l t : ℝ) (v : Ports E) :
    cycle (fun r => kick r P) (fun r => kick r Q) l t v = four (flip 1 P) (lever Q l) t v := by
  have h (r : ℝ) (w : Ports E) :
      quadrature (fun s => kick s Q) l r w = kick r (lever Q l) w := by
    rw [quadrature,lever,kick_scale]
    exact dual_eq hQ (by simp) _ w
  simp only [cycle,Function.comp_apply,h,inPhase,dual_eq hP,four,ContinuousLinearMap.mul_apply]

/-- Every pulse requires one *individual* oracle, never a product of two observables. -/
theorem program_eq (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (l : ℝ) (n : ℕ)
    (v : Ports E) : program (fun r => kick r P) (fun r => kick r Q) l n v =
      simulation P Q l n v := by
  unfold program simulation train
  generalize n^2 = k
  induction k with
  | zero => rw [pow_zero,Function.iterate_zero_apply,ContinuousLinearMap.one_apply]
  | succ k ih => rw [Function.iterate_succ_apply',ih,cycle_eq hP hQ,
      pow_succ',ContinuousLinearMap.mul_apply]

theorem simulation_error (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (hP' : ‖P‖ ≤ H) {l : ℝ} (hQ' : |l|/2 * ‖Q‖ ≤ H) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    ‖simulation P Q l n (join x 0) - join (kick l (hinge P Q) x) 0‖ ≤
      price H / n * ‖x‖ := by
  have e := train_error (flip_sa _ _) (lever_sa _ _)
    ((flip_norm (norm_one : ‖(1:ℂ)‖ = 1) P).trans hP') ((lever_norm Q l).trans hQ') hn
  change ‖simulation P Q l n (ADM.Slice.Block.J E E x) -
    ADM.Slice.Block.J E E (kick l (hinge P Q) x)‖ ≤ _
  rw [← exact_motor hP hQ,← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans_eq (by rw [LinearIsometry.norm_map]))

#print axioms simulation_error
#print axioms program_eq
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
