import Formal.RingChannel
import Formal.RingIntegrable
import Formal.RingDevice

/-!
At a record, a station can have an arbitrary finite-dimensional memory.
Its map carries a later test on that memory all the way back to the
original input. Local instruments compose only at the acting station.
The larger class here needs just positivity. A Choi instrument gives
such a step, including discarded quantum systems. Every attainable
score also has a strict finite Kraus implementation.
-/
noncomputable section
namespace RingMemory
open RingObservation RingAffine RingGram RingRun RingInstruments RingContinuum
open RingImplementation RingBorn RingForest RingChannel RingRadon MeasureTheory Matrix
open scoped ComplexOrder

universe u

structure Memory (K : Type) [Fintype K] where
  space : Type
  [finite : Fintype space]
  [eq : DecidableEq space]
  back : Map K space
  pos : Positive back

attribute [instance] Memory.finite Memory.eq

variable {E K J D O : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype K]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O] {Ω : Type u} [MeasurableSpace Ω]
    {e : Basis E J K} {R : RingHaar.Ring E} {x : E → ℝ}

abbrev Lab (E K : Type) [Fintype K] := E → Memory K

/-- A density of local maps from input D to output O, written in the
    direction in which effects propagate. -/
structure Family (μ : Measure Ω) (D O : Type)
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O] where
  op : Ω → Map D O
  pos : ∀ w, Positive (op w)
  integrable : ∀ V, Integrable (fun w => op w V) μ
  complete : (∫ w, op w (entries 1) ∂μ) = entries 1

def choi (Q : PositiveMeasure Ω (O × D)) (tp : RingChoi.TP Q) : Family Q.law D O :=
  ⟨branch Q,positive Q,integrate Q,RingChannel.complete Q tp⟩

def append (m : Memory K) (L : Map m.space O) (pos : Positive L) : Memory K where
  space := O
  back := m.back.comp L
  pos V hv := m.pos _ (pos V hv)

def effects (A : Lab E K) : States E K := fun i => Matrix.of ((A i).back (entries 1))

variable {μ : Measure Ω} (A : Lab E K) (a : E) (F : Family μ (A a).space O)

def advance (w : Ω) : Lab E K := Function.update A a (append (A a) (F.op w) (F.pos w))

omit [Fintype E] [DecidableEq E] in
theorem ok : RingTrace.Positive (effects A) :=
  fun i => (A i).pos _ Matrix.PosSemidef.one

omit [Fintype E] in
theorem passive (w : Ω) : Change a (effects A) (effects (advance A a F w)) := by
  intro j ne
  rw [effects,advance,Function.update_of_ne ne]
  rfl

omit [Fintype E] in
theorem active (w : Ω) : entries (effects (advance A a F w) a) =
    (A a).back (F.op w (entries 1)) := by
  rw [effects,advance,Function.update_self]
  rfl

omit [Fintype E] in
theorem integrable : Integrable (fun w => entries (effects (advance A a F w) a)) μ := by
  simp_rw [active]
  exact (A a).back.integrable_comp (F.integrable _)

omit [Fintype E] in
theorem restore : (∫ w, entries (effects (advance A a F w) a) ∂μ) =
    entries (effects A a) := by
  simp_rw [active]
  rw [(A a).back.integral_comp_comm (F.integrable _),F.complete]
  rfl

/-- The continuation is chosen by the classical outcome. We assume
    measurability of its score vector, and prove integrability. -/
inductive Tree (e : Basis E J K) (R : RingHaar.Ring E) : Lab E K → (E → ℝ) → Prop
  | stop (A : Lab E K) (U : Report E) : Tree e R A (pay e R (effects A) U)
  | act {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {A : Lab E K} {O : Type} [Fintype O] [DecidableEq O] {y : Ω → E → ℝ}
      (a : E) (F : Family μ (A a).space O) (meas : AEStronglyMeasurable y μ)
      (S : Set Ω) (full : ∀ᵐ w ∂μ, w ∈ S)
      (each : ∀ w ∈ S, Tree e R (advance A a F w) (y w)) :
      Tree e R A (∫ w, y w ∂μ)

variable [Nonempty E] [Nonempty K] {A a F}

theorem Tree.finite (h : Tree.{u} e R A x) : Run e R (effects A) x := by
  induction h with
  | stop A U => exact refine_all e R U (ok A)
  | @act Ω _ μ _ A O _ _ y a F meas _ full _ ih =>
    have child : ∀ᵐ w ∂μ, Run e R (effects (advance A a F w)) (y w) := full.mono ih
    have same := Filter.Eventually.of_forall (f := ae μ) (passive A a F)
    have cont := RingIntegrable.continuation same (integrable A a F) meas child
    have both : Integrable (fun w => pair (effects (advance A a F w) a) (y w)) μ :=
      (integrable A a F).prodMk cont
    apply combine (ok A) same _ child
    refine ⟨both,Prod.ext ?_ ?_⟩
    · exact ((ContinuousLinearMap.fst ℝ (Entries K) (E → ℝ)).integral_comp_comm both).symm.trans
        (restore A a F)
    exact ((ContinuousLinearMap.snd ℝ (Entries K) (E → ℝ)).integral_comp_comm both).symm

variable [DecidableEq K]

def strict (B : States E K) : Lab E K :=
  fun i => ⟨K,pull (B i),pull_positive _⟩

def start (E K : Type) [Fintype K] [DecidableEq K] : Lab E K := strict (identity E K)

omit [Fintype E] [DecidableEq E] [Nonempty E] [Nonempty K] in
theorem strict_effects (B : States E K) : effects (strict B) = RingDevice.effects B := by
  funext i
  exact congrArg Matrix.of (pull_one (B i))

omit [Fintype E] [DecidableEq E] [Nonempty E] [Nonempty K] in
theorem initial : effects (start E K) = identity E K := by
  rw [start,strict_effects]
  funext i
  simp [RingDevice.effects,identity,gram]

variable {I : Type} [Fintype I]

def discrete [MeasurableSpace I] [MeasurableSingletonClass I] (B : I → Mat K)
    (h : ∑ i, gram (B i) = 1) : Family (Measure.count : Measure I) K K where
  op i := pull (B i)
  pos i := pull_positive _
  integrable _ := integrable_count_iff.mpr (hasSum_fintype _).summable
  complete := by
    rw [integral_count]
    funext j k
    simp only [pull_one,entries,Finset.sum_apply,← Matrix.sum_apply,h]

omit [Fintype E] [Nonempty E] [Nonempty K] in
theorem evolve [MeasurableSpace I] [MeasurableSingletonClass I] (B : I → Mat K)
    (h : ∑ i, gram (B i) = 1) (C : States E K) (a : E) (i : I) :
    advance (strict C) a (discrete B h) i = strict (RingDevice.next C a (B i)) := by
  funext j
  by_cases hj : j = a
  · subst j
    rw [advance,Function.update_self]
    simp only [strict,RingDevice.next,Function.update_self,append,discrete,chain]
  rw [advance,Function.update_of_ne hj]
  simp only [strict,RingDevice.next,Function.update_of_ne hj]

omit [Nonempty E] [Nonempty K] in
theorem embed {C : States E K} (h : RingDevice.Device e R C x) : Tree.{0} e R (strict C) x := by
  induction h with
  | stop C U =>
    rw [← strict_effects]
    exact Tree.stop _ _
  | @act I _ C y a B h _ ih =>
    letI : MeasurableSpace I := ⊤
    haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    rw [← integral_count]
    apply Tree.act (A := strict C) (y := y) a (discrete B h) (measurable_of_finite _).aestronglyMeasurable
      Set.univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    intro i _
    rw [evolve]
    exact ih i

theorem equivalence :
    Tree.{0} e R (start E K) x ↔ RingDevice.Device e R (identity E K) x := by
  refine ⟨fun h => RingDevice.at_root.mpr (implement ?_),embed⟩
  simpa only [initial] using h.finite

end RingMemory
