import LatticeChartBox

/-! # Independent sine parametrization of all active TT directions -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
variable {S : Finset Site}

def field (x : Coord S) : Tensor R := metricField S (extend x)
def signal (x : Coord S) : Coord S := fun i b => Real.sin (x i b)

def lengthAngle (S : Finset Site) : Input S →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _

def xAngle (S : Finset Site) : Input S →L[ℝ] Coord S :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)

def pAngle (S : Finset Site) : Input S →L[ℝ] Coord S :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)

def channel (i : ↥S) (b : Fin 2) : Coord S →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj b : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Coord S →L[ℝ] (Fin 2 → ℝ))

theorem field_trig (x : Coord S) : Transverse (field x) :=
  metric_tt S (extend x)

theorem extend_scale (x : Coord S) (r : ℝ) :
    extend (r • x) = r • extend x := by
  funext i
  simp only [extend,Pi.smul_apply]
  split <;> simp

theorem field_scale (x : Coord S) (r : ℝ) :
    field (r • x) = r • field x := by
  funext i j
  exact congrFun ((congrArg (synth S) (extend_scale x r)).trans
    (LatticeCharge.synth_smul S r _)) (some (i,j))

theorem field_add (x y : Coord S) : field (x+y) = field x + field y := by
  have he : extend (x+y) = extend x + extend y := by
    funext i
    simp only [extend,Pi.add_apply]
    split <;> simp
  funext i j
  exact congrFun ((congrArg (synth S) he).trans (LatticeCharge.synth_add S _ _)) (some (i,j))

@[simp] theorem field_zero : field (0 : Coord S) = 0 := by
  simpa only [zero_smul] using field_scale (0 : Coord S) 0

theorem field_sum (x : Coord S) (i j : I) :
    field x i j = ∑ w : ↥S,
      (x w 0 • TensorForm.vector (idx w.val 0) (some (i,j)) +
       x w 1 • TensorForm.vector (idx w.val 1) (some (i,j))) := by
  change synth S (extend x) (some (i,j)) = _
  rw [synth,← Finset.sum_attach]
  simp only [Finset.sum_apply,LatticeCharge.sectionField,Pi.add_apply,Pi.smul_apply,
    extend_at x _ (Subtype.property _),Finset.attach_eq_univ]

theorem vector_trig (l : TensorForm.Index) (i j : I) :
    Trig (TensorForm.vector l (some (i,j))) :=
  tensor_poly l.1.val (LatticeTT.pol l.1.val l.2.1) (TensorForm.shift l.2.2) i j

theorem Modes.fin {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Finset A) {f : E → A → R} (h : ∀ i, Modes (fun s => f s i)) :
    Modes (fun s => ∑ i ∈ T, f s i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .trig .zero
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem angular_shape (l : Input S →L[ℝ] Coord S) :
    Shape (fun d => field (signal (l d))) := by
  refine ⟨fun _ => field_trig _,fun i j => ?_⟩
  simp only [field_sum]
  apply Modes.fin
  intro k
  exact .add (.wave ((channel k 0).comp l) (vector_trig (idx k.val 0) i j))
    (.wave ((channel k 1).comp l) (vector_trig (idx k.val 1) i j))

#print axioms angular_shape
#print axioms field_add
end ADM.Quantum.LatticeChart
