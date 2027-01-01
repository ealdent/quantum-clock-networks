import GowdyVolumeStrongArrival

/-! # Clock tests and their ordered selective updates on one physical space -/
noncomputable section
namespace ADM.Gowdy.VolumeSequence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History VolumeProp VolumeFlow VolumeChannel VolumeCrossing
open Set MeasureTheory ArealWindow
open ArealFourier (tensor tensor_sub tensor_norm)
open scoped InnerProductSpace ENNReal

/-- A yes outcome at a specified log area. A no outcome is encoded using the complement. -/
structure Test where
  b : ℝ
  S : Set ℝ
  measurable : MeasurableSet S

def Test.neg (e : Test) : Test := ⟨e.b,e.Sᶜ,e.measurable.compl⟩
def above (b c : ℝ) : Test := ⟨b,Ioi c,measurableSet_Ioi⟩

def window (d : ℝ → ℝ) (e : Test) : Set ℝ :=
  (fun q => q + (d e.b + 3/4*e.b)) ⁻¹' e.S

theorem measurable (d : ℝ → ℝ) (e : Test) : MeasurableSet (window d e) :=
  e.measurable.preimage (measurable_id.add_const _)

def accept (d : ℝ → ℝ) : List Test → Set ℝ
  | [] => univ
  | e::es => accept d es ∩ window d e

theorem accepted (d : ℝ → ℝ) (es : List Test) : MeasurableSet (accept d es) := by
  induction es with
  | nil => exact MeasurableSet.univ
  | cons e _ hi => exact hi.inter (measurable d e)

theorem accept_iff (d : ℝ → ℝ) (es : List Test) (q : ℝ) :
    q ∈ accept d es ↔ ∀ e ∈ es, q + (d e.b + 3/4*e.b) ∈ e.S := by
  induction es with
  | nil => simp [accept]
  | cons e es hi =>
    rw [accept,mem_inter_iff,hi,and_comm,List.forall_mem_cons]
    rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Model E)

def encode (s : ℝ) (v : E) (g : Weyl.H) : Kin E := shift s (tensor (Weyl.fourier.symm g) v)

omit [CompleteSpace E] in
theorem encode_sub (s : ℝ) (v : E) (g h : Weyl.H) :
    encode s v (g-h) = encode s v g - encode s v h := by
  rw [encode,encode,encode,map_sub,tensor_sub,map_sub]

omit [CompleteSpace E] in
theorem encode_norm (s : ℝ) (v : E) (g : Weyl.H) :
    ‖encode s v g‖ = ‖g‖ * ‖v‖ := by
  rw [encode,LinearIsometryEquiv.norm_map,tensor_norm,LinearIsometryEquiv.norm_map]

def project (e : Test) (x : Kin E) : Kin E :=
  (slice A e.b).symm (event e.measurable (slice A e.b x))

theorem project_above (b c : ℝ) (x : Kin E) :
    project A (above b c) x = (crossing A c).event (measurableSet_Iic (a := b)) x :=
  (event_by A c b x).symm

theorem project_sub (e : Test) (x y : Kin E) :
    project A e (x-y) = project A e x - project A e y := by
  rw [project,project,project,map_sub,map_sub,map_sub]

theorem project_norm (e : Test) (x : Kin E) :
    ‖project A e x‖ = ‖event e.measurable (slice A e.b x)‖ :=
  (slice A e.b).symm.norm_map _

theorem project_le (e : Test) (x : Kin E) : ‖project A e x‖ ≤ ‖x‖ := by
  rw [project_norm]
  exact (event_le _ _).trans_eq ((slice A e.b).norm_map _)

def run : List Test → Kin E → Kin E
  | [], x => x
  | e::es, x => run es (project A e x)

theorem run_le (es : List Test) (x y : Kin E) :
    ‖run A es x - run A es y‖ ≤ ‖x-y‖ := by
  induction es generalizing x y with
  | nil => exact le_rfl
  | cons e es hi =>
    rw [run,run]
    exact (hi _ _).trans ((congrArg norm (project_sub A e x y).symm).le.trans (project_le A _ _))

#print axioms Test
#print axioms Test.neg
#print axioms above
#print axioms window
#print axioms measurable
#print axioms accept
#print axioms accepted
#print axioms accept_iff
#print axioms encode
#print axioms encode_sub
#print axioms encode_norm
#print axioms project
#print axioms project_above
#print axioms project_sub
#print axioms project_norm
#print axioms project_le
#print axioms run
#print axioms run_le

end ADM.Gowdy.VolumeSequence
