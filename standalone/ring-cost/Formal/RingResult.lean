import Formal.RingConcentrate
import Formal.RingBenchmark
import Formal.RingPorts
import Formal.RingTail
import Formal.RingTranscript
import Formal.RingHistory
import Mathlib.Analysis.Convex.Integral
import Formal.RingTriangleGap

/-!
Ring cost for finite instruments, measurable integral readouts and
the closure of randomized edge score vectors. Everything here uses
one balanced probe per oriented edge and preassigned ideal Bell pairs.
-/
noncomputable section
namespace RingResult
open RingObservation RingGraph RingStation RingRun RingInstruments RingCap
open RingReceiver RingStar RingScore MeasureTheory

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : RingHaar.Ring E)

open scoped Fin.CommRing in
/-- A cyclic successor exists at every positive ring size. -/
def cycle (n : ℕ) [NeZero n] : RingHaar.Ring (Fin n) where
  next := Equiv.addRight 1
  cyclic i j := by
    have step (k : ℕ) : (Equiv.addRight (1 : Fin n))^[k] i = i + (k : Fin n) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply',ih,Equiv.coe_addRight,Nat.cast_succ]; exact add_assoc _ _ _
    exact ⟨(j-i).val,by rw [step,Fin.cast_val_eq_self]; abel⟩

/-- Each indexed pair has two different endpoints. Different pairs
    may connect the same stations and are charged separately. -/
def legal {n : ℕ} (X : Links E (Fin n)) := ∀ j, (X j).1 ≠ (X j).2

/-- Actual finite protocol scores before randomization and limits. -/
def finiteScores (k : ℕ) : Set (E → ℝ) :=
  {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
    RingLaboratory.Experiment R (RingPhysical.state R X) x}

/-- Score vectors available with at most k preassigned Bell pairs per run,
    arbitrary shared randomness and limits in the simultaneous edge scores. -/
def limits (k : ℕ) := closure (convexHull ℝ (finiteScores R k))
def target (E : Type) [Fintype E] := fun _ : E => optimum (Fintype.card E)
def sufficient (R : RingHaar.Ring E) := {k | target E ∈ limits R k}
def cost : ℕ := sInf (sufficient R)
def finiteCost : ℕ := sInf {k | target E ∈ finiteScores R k}

omit [Nonempty E] in
/-- Begin with the product of the actual two-qubit amplitudes. -/
theorem occupation (k : ℕ) :
    finiteScores R k = {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
      RingLaboratory.Experiment R (RingPairs.input R X) x} := by
  simp only [finiteScores,RingPairs.equivalent]

omit [Nonempty E] in
theorem device (k : ℕ) :
    finiteScores R k = {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
      RingDevice.Device (basis R X) R (identity E _) x} := by
  simp only [finiteScores,RingLaboratory.reduction]

omit [Nonempty E] in
theorem procedure (k : ℕ) :
    finiteScores R k = {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
      Procedure (basis R X) R (identity E _) x} := by
  simp only [device,RingDevice.at_root]

theorem unpadded (k : ℕ) :
    finiteScores R k = {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
      RingMemory.Tree.{0} (basis R X) R (RingPadding.labs X) x} := by
  simp only [finiteScores,RingPorts.unpadded]

theorem local_maps (k : ℕ) :
    finiteScores R k = {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
      RingMemory.Tree.{0} (basis R X) R (RingMemory.start E _) x} := by
  simp only [device,RingMemory.equivalence]

theorem continuous_outcomes (k : ℕ) :
    finiteScores R k = {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
      RingContinuum.Readout.{0} (basis R X) R (identity E _) x} := by
  simp only [procedure,RingImplementation.continuum_iff]

omit [Nonempty E] in
/-- Arbitrary randomized selection of score vectors in the closed model. -/
theorem mix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {f : Ω → E → ℝ} (h : ∀ᵐ w ∂μ, f w ∈ limits R k) (ok : Integrable f μ) :
    (∫ w, f w ∂μ) ∈ limits R k :=
  (convex_convexHull ℝ (finiteScores R k)).closure.integral_mem isClosed_closure h ok

/-- Countably many possible rounds, arbitrary finite local memory at
    each record. A nonterminal branch at a cutoff contributes zero. -/
theorem indefinite {V : Type} {n k : ℕ} (low : n ≤ k) (X : Links E (Fin n)) (leg : legal X)
    (D : RingMachine.Machine V E (Input (Fin n))) (v : V)
    (init : RingMemory.effects (D.lab v) = identity E _) (reg : RingMachine.Regular D (basis R X) R) :
    RingMachine.result D (basis R X) R v ∈ limits R k := by
  apply isClosed_closure.mem_of_tendsto (RingMachine.converges reg v)
  apply Filter.Eventually.of_forall
  intro t
  refine subset_closure (subset_convexHull ℝ (finiteScores R k) ?_)
  have h := RingMachine.finite D reg t v
  rw [RingMachine.M,init] at h
  rw [procedure]
  exact ⟨n,low,X,leg,RingImplementation.implement h⟩

open scoped RingHaar in
/-- Equality at a finite observation, including true local ports,
    the Born law of the hidden phases, and the report coordinates. -/
theorem history (k : ℕ) :
    finiteScores R k = {x | ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
      ∃ μ : Measure (RingHistory.Sample E), IsProbabilityMeasure μ ∧
      RingRecord.Prefix (basis R X) R Prod.fst (RingHistory.visible E) (RingPadding.labs X) μ ∧
      RingRecord.score R Prod.fst μ RingHistory.out = x} := by
  ext x
  constructor
  · rintro ⟨n,low,X,leg,h⟩
    exact ⟨n,low,X,leg,RingHistory.experiment R X h⟩
  rintro ⟨n,low,X,leg,μ,prob,p,rfl⟩
  rw [unpadded]
  refine ⟨n,low,X,leg,p.realize RingHistory.reads_out ?_⟩
  exact RingRecord.integrable R _ measurable_fst fun i =>
    (RingHistory.reads_out i).mono (measurable_iff_comap_le.mp measurable_snd) le_rfl

open scoped RingHaar in
/-- The limit can also be scored on an entire infinite transcript.
    The hypothesis supplies local realizations of *observations* at
    every finite depth. It does not mention the reports or their scores. -/
theorem transcript {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n k : ℕ} (low : n ≤ k) (X : Links E (Fin n)) (leg : legal X)
    (F : Filtration ℕ mΩ) {Z : Ω → E → Circle} (z : Measurable Z)
    (prefixes : ∀ t, RingRecord.Prefix (basis R X) R Z ⟨F t⟩ (RingPadding.labs X) μ)
    (U : Ω → RingForest.Report E) (obs : RingRecord.reads (RingTranscript.allRecords F) U) :
    RingRecord.score R Z μ U ∈ limits R k := by
  apply isClosed_closure.mem_of_tendsto (RingTranscript.converges R z obs)
  apply Filter.Eventually.of_forall
  intro t
  apply subset_closure
  apply subset_convexHull ℝ
  rw [unpadded]
  exact ⟨n,low,X,leg,(prefixes t).realize (RingTranscript.observable μ F U t)
    (RingTranscript.available R z U F t)⟩

omit [Nonempty E] in
theorem included (k : ℕ) : limits R k ⊆ attainable R k := by
  apply closure_mono
  apply convexHull_mono
  rw [procedure]
  rintro x ⟨n,d,X,_,h⟩
  exact ⟨n,d,X,h.run⟩

theorem joint_attains (many : 2 ≤ Fintype.card E) :
    ∑ i, contribution R (rows R i) (report R i) = target E := by
  simp only [tight R (aligned R _),budget_sum,
    show ∑ i, RingGram.pureBlock (rows R i) = 1 from complete R,root many]
  rfl

open scoped ComplexOrder in
/-- A complete finite POVM on the entire probe and auxiliary register
    space, for any fixed assignment, with all physical edge scores. -/
theorem joint_physical {L : Type} [Fintype L] [DecidableEq L] (X : Links E L)
    (many : 2 ≤ Fintype.card E) :
    ∃ (F : Option (Labels E) → RingGram.Mat (RingJointInput.Register E L))
      (U : Option (Labels E) → RingForest.Report E),
      (∀ j, (F j).PosSemidef) ∧ ∑ j, F j = 1 ∧
      ∑ j, RingJointLift.term R X (F j) (U j) = target E := by
  exact ⟨RingJointLift.effect R X (rows R),RingJointLift.report (report R),
    RingJointLift.positive R X _,RingJointLift.full R X (complete R),
    (RingJointLift.preserves R X (complete R) (report R)).trans (joint_attains R many)⟩

/-- In the occupation basis, with no reference to encoded words, the unrestricted
    score set has a greatest element in the coordinatewise order. A single POVM
    attains every coordinate, even when compared to arbitrary measurable readouts. -/
theorem greatest {L : Type} [Fintype L] [DecidableEq L] (X : Links E L)
    (many : 2 ≤ Fintype.card E) :
    IsGreatest (RingBenchmark.joint R X) (target E) := by
  constructor
  · obtain ⟨F,U,pos,all,att⟩ := joint_physical R X many
    letI : MeasurableSpace (Option (Labels E)) := ⊤
    haveI : MeasurableSingletonClass (Option (Labels E)) := ⟨fun _ => trivial⟩
    obtain ⟨Q,hQ,eq⟩ := RingBenchmark.from_family R X F pos all U
    exact ⟨_,inferInstance,Q,U,hQ,fun _ => measurable_of_finite _,eq.trans att⟩
  rintro x ⟨Ω,m,Q,U,hQ,obs,rfl⟩ i
  exact RingBenchmark.bound R X Q many hQ U i (obs i)

/-- The same optimum when outcomes are integrated before phases. -/
theorem joint_score (many : 2 ≤ Fintype.card E) [MeasurableSpace (Labels E)]
    [MeasurableSingletonClass (Labels E)] :
    RingPOVM.score R Measure.count (fun j => RingImplementation.entries (RingGram.pureBlock
      (rows R j))) (report R) = target E := by
  rw [RingPOVM.finite R (rows R) (complete R),joint_attains R many]

/-- The constructive half uses a single finite instrument tree. -/
theorem construction (many : 2 ≤ Fintype.card E) :
    target E ∈ finiteScores R (Fintype.card E - 2) := by
  let S := build R (Classical.arbitrary E) many
  rw [procedure]
  exact ⟨_,le_rfl,S.pairs,S.far,RingConcentrate.optimal S⟩

theorem upper (many : 2 ≤ Fintype.card E) : Fintype.card E - 2 ∈ sufficient R :=
  subset_closure (subset_convexHull ℝ _ (construction R many))

theorem sandwich (many : 2 ≤ Fintype.card E) :
    cost R ≤ finiteCost R ∧ finiteCost R ≤ Fintype.card E - 2 := by
  have att : target E ∈ finiteScores R (finiteCost R) :=
    Nat.sInf_mem (s := {k | target E ∈ finiteScores R k}) ⟨_,construction R many⟩
  exact ⟨Nat.sInf_le (show finiteCost R ∈ sufficient R from
    subset_closure (subset_convexHull ℝ _ att)),Nat.sInf_le (construction R many)⟩

theorem edge_bound (many : 2 ≤ Fintype.card E) {k : ℕ} {x : E → ℝ}
    (h : x ∈ limits R k) (i : E) : x i ≤ optimum (Fintype.card E) := by
  let m := optimum (Fintype.card E)
  suffices limits R k ⊆ {y | y i ≤ m} from this h
  apply closure_minimal _ (isClosed_le (continuous_apply i) continuous_const)
  have convex : Convex ℝ {y : E → ℝ | y i ≤ m} := by
    intro f u g v a b ha hb hab
    exact (add_le_add (mul_le_mul_of_nonneg_left (show f i ≤ m from u) ha)
      (mul_le_mul_of_nonneg_left (show g i ≤ m from v) hb)).trans_eq
      (by rw [← add_mul,hab,one_mul])
  apply convexHull_min _ convex
  rw [procedure]
  rintro y ⟨_,_,_,_,p⟩
  have d := run_bound p.run i
  rw [initial _ many] at d
  exact d

theorem mean_iff (many : 2 ≤ Fintype.card E) {k : ℕ} {x : E → ℝ}
    (h : x ∈ limits R k) : mean x = optimum (Fintype.card E) ↔ x = target E := by
  refine ⟨fun eq => ?_,fun eq => eq ▸ constant _⟩
  have z : ∑ i, (optimum (Fintype.card E) - x i) = 0 := by
    rw [mean,div_eq_iff (by positivity)] at eq
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,eq,mul_comm,sub_self]
  funext i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (edge_bound R many h i))).mp z i (Finset.mem_univ _))).symm

/-- A single strictly positive deficit works for every subthreshold budget,
    every placement of the extra pairs and the entire randomized score closure. -/
theorem gap (many : 4 ≤ Fintype.card E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k < (Fintype.card E + 1) / 2,
      ∀ x ∈ limits R k, mean x ≤ optimum (Fintype.card E) - δ := by
  obtain ⟨d,pos,le⟩ := score_gap R many
  exact ⟨d,pos,fun k low x h => le _ low x (included R k h)⟩

theorem lower (many : 4 ≤ Fintype.card E) {k : ℕ} (h : k ∈ sufficient R) :
    (Fintype.card E + 1) / 2 ≤ k :=
  RingRun.lower many (included R k h)

theorem minimum (many : 2 ≤ Fintype.card E) : cost R ∈ sufficient R :=
  Nat.sInf_mem ⟨_,upper R many⟩

theorem bounds (many : 4 ≤ Fintype.card E) :
    (Fintype.card E + 1) / 2 ≤ cost R ∧ cost R ≤ Fintype.card E - 2 :=
  ⟨lower R many (minimum R (by omega)),Nat.sInf_le (upper R (by omega))⟩

/-- The ring cost interval for the score closure and exact finite attainment. -/
theorem interval (many : 4 ≤ Fintype.card E) :
    (Fintype.card E + 1) / 2 ≤ cost R ∧ cost R ≤ finiteCost R ∧
    finiteCost R ≤ Fintype.card E - 2 :=
  ⟨(bounds R many).1,sandwich R (by omega)⟩

theorem triangle_gap (n : Fintype.card E = 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ limits R 0, mean x ≤ optimum (Fintype.card E) - δ := by
  let X : Links E (Fin 0) := fun i => i.elim0
  obtain ⟨δ,pos,le⟩ := RingTriangle.gap.{0} n R X
  refine ⟨δ,pos,?_⟩
  suffices limits R 0 ⊆ {x | mean x ≤ optimum (Fintype.card E) - δ} from fun _ h => this h
  apply closure_minimal _ (isClosed_le mean_cont continuous_const)
  apply convexHull_min _ (mean_half _)
  rw [procedure]
  rintro x ⟨m,hm,Y,_,h⟩
  have : m = 0 := by omega
  subst m
  have eq : Y = X := funext fun i => i.elim0
  subst Y
  obtain ⟨_,_,_,_,_,trial,e⟩ := h.run.fixed
  change mean x ≤ _
  rw [e]
  exact le trial

theorem three (n : Fintype.card E = 3) : cost R = 1 := by
  have ub : cost R ≤ Fintype.card E - 2 := Nat.sInf_le (upper R (by omega))
  by_contra ne
  have zero : cost R = 0 := by omega
  have h : target E ∈ limits R (cost R) := minimum R (by omega)
  rw [zero] at h
  obtain ⟨δ,pos,b⟩ := triangle_gap R n
  have d := b _ h
  unfold target at d
  rw [constant] at d
  exact (sub_lt_self _ pos).not_ge d

theorem four (n : Fintype.card E = 4) : cost R = 2 := by
  have h := bounds R (by omega)
  omega

theorem five (n : Fintype.card E = 5) : cost R = 3 := by
  have h := bounds R (by omega)
  omega

theorem no_optimal_sequence (many : 4 ≤ Fintype.card E)
    (k : ℕ → ℕ) (low : ∀ i, k i < (Fintype.card E + 1) / 2)
    (x : ℕ → E → ℝ) (ok : ∀ i, x i ∈ limits R (k i)) :
    ¬ Filter.Tendsto x Filter.atTop (nhds (target E)) := by
  obtain ⟨δ,pos,le⟩ := gap R many
  intro tends
  have d : mean (target E) ≤ optimum (Fintype.card E) - δ :=
    isClosed_Iic.mem_of_tendsto ((mean_cont.tendsto _).comp tends)
      (Filter.Eventually.of_forall (fun i => le _ (low i) _ (ok i)))
  unfold target at d
  rw [constant] at d
  exact (sub_lt_self _ pos).not_ge d

/-- A single closed formula for the three small ring costs. -/
theorem small (lo : 3 ≤ Fintype.card E) (hi : Fintype.card E ≤ 5) :
    cost R = Fintype.card E - 2 := by
  have h : Fintype.card E = 3 ∨ Fintype.card E = 4 ∨ Fintype.card E = 5 := by omega
  rcases h with d|d|d
  · rw [three R d,d]
  · rw [four R d,d]
  · rw [five R d,d]

theorem small_finite (lo : 3 ≤ Fintype.card E) (hi : Fintype.card E ≤ 5) :
    finiteCost R = Fintype.card E - 2 := by
  obtain ⟨l,h⟩ := sandwich R (by omega)
  rw [small R lo hi] at l
  exact le_antisymm h l

/-- The mean deficit controls all edges simultaneously, including after taking limits. -/
theorem distance (many : 2 ≤ Fintype.card E) {k : ℕ} {x : E → ℝ} (h : x ∈ limits R k) :
    dist (target E) x ≤ (Fintype.card E : ℝ) * (optimum (Fintype.card E) - mean x) := by
  have d (i : E) (_ : i ∈ Finset.univ) : 0 ≤ optimum (Fintype.card E) - x i :=
    sub_nonneg.mpr (edge_bound R many h i)
  have hN : (Fintype.card E : ℝ) ≠ 0 := by positivity
  have e : ∑ i, (optimum (Fintype.card E) - x i) =
      (Fintype.card E : ℝ) * (optimum (Fintype.card E) - mean x) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mean,mul_sub,mul_div_cancel₀ _ hN]
  rw [← e]
  apply (dist_pi_le_iff (Finset.sum_nonneg d)).2
  intro i
  rw [Real.dist_eq,target,abs_of_nonneg (d i (Finset.mem_univ _))]
  exact Finset.single_le_sum d (Finset.mem_univ _)

/-- At the joint optimum the outer randomization over protocols is dispensable.
    This argument does not assert that all finite scores form a convex set. -/
theorem target_closure (many : 2 ≤ Fintype.card E) (k : ℕ) :
    target E ∈ limits R k ↔ target E ∈ closure (finiteScores R k) := by
  refine ⟨fun h => Metric.mem_closure_iff.mpr ?_,fun h => closure_mono (subset_convexHull ℝ (finiteScores R k)) h⟩
  intro ε pos
  have hN : (0 : ℝ) < Fintype.card E := by positivity
  let b := optimum (Fintype.card E) - ε / Fintype.card E
  have high : ∃ x ∈ finiteScores R k, b < mean x := by
    by_contra! low
    have u : limits R k ⊆ {x | mean x ≤ b} :=
      closure_minimal (convexHull_min (fun x hx => low x hx) (mean_half b))
        (isClosed_le mean_cont continuous_const)
    have d : mean (target E) ≤ b := u h
    unfold target at d
    rw [constant] at d
    exact (sub_lt_self _ (div_pos pos hN)).not_ge d
  obtain ⟨x,hx,lt⟩ := high
  refine ⟨x,hx,(distance R many (k := k) (subset_closure
    (subset_convexHull ℝ _ hx))).trans_lt ?_⟩
  rw [mul_comm,← lt_div_iff₀ hN]
  exact (sub_lt_comm.mp lt)

/-- The operational meaning of the optimum in the closed randomized model.
    A single choice of endpoints and pair count suffices throughout the
    approximating sequence. Local measurements may still depend on the index. -/
theorem fixed_allocation (many : 2 ≤ Fintype.card E) (k : ℕ) :
    target E ∈ limits R k ↔
      ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧
        ∃ x : ℕ → E → ℝ, (∀ t, RingLaboratory.Experiment R (RingPhysical.state R X) (x t)) ∧
          Filter.Tendsto x Filter.atTop (nhds (target E)) := by
  let pool (j : Σ b : Fin (k+1), Links E (Fin b.val)) : Set (E → ℝ) :=
    {x | legal j.2 ∧ RingLaboratory.Experiment R (RingPhysical.state R j.2) x}
  have eq : finiteScores R k = ⋃ j, pool j := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,low,X,leg,h⟩
      exact ⟨⟨⟨n,Nat.lt_succ_iff.mpr low⟩,X⟩,leg,h⟩
    rintro ⟨⟨n,X⟩,leg,h⟩
    exact ⟨n.val,Nat.lt_succ_iff.mp n.isLt,X,leg,h⟩
  rw [target_closure R many,eq,closure_iUnion_of_finite,Set.mem_iUnion]
  constructor
  · rintro ⟨⟨n,X⟩,h⟩
    obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp h
    exact ⟨n.val,Nat.lt_succ_iff.mp n.isLt,X,(hx 0).1,x,fun i => (hx i).2,ht⟩
  rintro ⟨n,low,X,leg,x,hx,ht⟩
  exact ⟨⟨⟨n,Nat.lt_succ_iff.mpr low⟩,X⟩,
    mem_closure_iff_seq_limit.mpr ⟨x,fun i => ⟨leg,hx i⟩,ht⟩⟩

/-- Operational separation with neither the explicit target formula nor
    any intermediate row conditions in the hypotheses. -/
theorem physical_gap (many : 4 ≤ Fintype.card E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n < (Fintype.card E + 1) / 2,
      ∀ X : Links E (Fin n), legal X → ∀ y, IsGreatest (RingBenchmark.joint R X) y →
        ∀ x, RingLaboratory.Experiment R (RingPairs.input R X) x → mean x ≤ mean y - δ := by
  obtain ⟨δ,pos,h⟩ := gap R many
  refine ⟨δ,pos,?_⟩
  intro n low X leg y top x p
  have att : x ∈ finiteScores R n := by
    rw [occupation]
    exact ⟨n,le_rfl,X,leg,p⟩
  rw [top.unique (greatest R X (by omega))]
  unfold target
  rw [constant]
  exact h n low x (subset_closure (subset_convexHull ℝ _ att))

/-- Exact attainment using a single finite protocol, stated without an
    assumed formula for the target or an assumed word representation. -/
theorem finite_iff (many : 2 ≤ Fintype.card E) (k : ℕ) :
    target E ∈ finiteScores R k ↔
      ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧ ∃ y : E → ℝ,
        RingLaboratory.Experiment R (RingPairs.input R X) y ∧
        IsGreatest (RingBenchmark.joint R X) y := by
  rw [occupation]
  constructor
  · rintro ⟨n,low,X,leg,p⟩
    exact ⟨n,low,X,leg,_,p,greatest R X many⟩
  rintro ⟨n,low,X,leg,y,p,top⟩
  exact ⟨n,low,X,leg,top.unique (greatest R X many) ▸ p⟩

/-- The budget criterion stated entirely with physical probes and measurements.
    One fixed legal placement supports a sequence of local instruments whose
    simultaneous edge scores tend to the greatest unrestricted score vector. -/
theorem operational_iff (many : 2 ≤ Fintype.card E) (k : ℕ) :
    k ∈ sufficient R ↔
      ∃ n ≤ k, ∃ X : Links E (Fin n), legal X ∧ ∃ y : E → ℝ,
        IsGreatest (RingBenchmark.joint R X) y ∧ ∃ x : ℕ → E → ℝ,
          (∀ t, RingLaboratory.Experiment R (RingPairs.input R X) (x t)) ∧
          Filter.Tendsto x Filter.atTop (nhds y) := by
  rw [sufficient,Set.mem_setOf,fixed_allocation R many]
  constructor
  · rintro ⟨n,low,X,leg,x,hx,ht⟩
    exact ⟨n,low,X,leg,_,greatest R X many,x,
      fun t => (RingPairs.equivalent R X).mpr (hx t),ht⟩
  rintro ⟨n,low,X,leg,y,top,x,hx,ht⟩
  exact ⟨n,low,X,leg,x,fun t => (RingPairs.equivalent R X).mp (hx t),
    top.unique (greatest R X many) ▸ ht⟩

end RingResult
