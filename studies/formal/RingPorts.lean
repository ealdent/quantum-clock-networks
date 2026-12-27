import Formal.RingPadding
import Formal.RingLaboratory

/-!
Pass between the padded state-vector experiment and a protocol whose
initial memory has only the incident ports. A site can wait until its
first measurement to append its local zero registers. The correspondence
holds on pairs of input columns, including their coherences.
-/
noncomputable section
namespace RingPorts
open RingStation RingGraph RingGram RingChannel RingImplementation RingKraus
open RingMemory RingObservation RingProduct RingRun RingBorn RingLaboratory
open RingPadding MeasureTheory Matrix

variable {E L K J I : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype J] [Fintype L] [DecidableEq L] [Fintype I]
    {R : RingHaar.Ring E} {X : Links E L} {e : Basis E J K}

def Ready (e : Basis E J K) (A : Lab E K) (C : E → Mat K) :=
  ∀ i, ∃ T : Matrix K (A i).space ℂ, gram T = 1 ∧
    ∀ (V : Entries K) (u v : Finset E × J),
      (A i).back (pull T V) (e u i) (e v i) = pull (C i) V (e u i) (e v i)

omit [Fintype E] in
theorem begin_at (R : RingHaar.Ring E) (X : Links E L) :
    Ready (basis R X) (labs X) (identity E _) := by
  intro i
  refine ⟨RingPadding.insert X i,isometry X i,?_⟩
  intro V u v
  let x := actual X i R u.1 u.2
  let y := actual X i R v.1 v.2
  have d : pull (1 : Mat (Input L)) V = V := by
    change entries ((1 : Mat (Input L))ᴴ * Matrix.of V * 1) = V
    rw [conjTranspose_one,one_mul,mul_one]; rfl
  have s : basis R X u i = pad X i x := (physical X i R _ _).symm
  have t : basis R X v i = pad X i y := (physical X i R _ _).symm
  rw [s,t,identity,d]
  change discard X i (pull (RingPadding.insert X i) V) _ _ = _
  rw [removed,empty,empty,if_pos rfl,recover,recover,inserted]

variable {A : Lab E K} {C : E → Mat K}

omit [DecidableEq K] in
theorem reduced (h : Ready e A C) :
    reduce e (effects A) = reduce e (RingDevice.effects C) := by
  have d : (joint (effects A)).submatrix e e = (joint (RingDevice.effects C)).submatrix e e := by
    ext u v
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨T,t,p⟩ := h i
    haveI := Classical.decEq K
    have q := p (entries 1) u v
    rw [pull_one,t,pull_one] at q
    exact q
  rw [reduce,reduce,d]

omit [Fintype E] [Fintype J] in
theorem keep (h : Ready e A C) (a : E)
    (B : I → Mat K) (complete : ∑ i, gram (B i) = 1)
    [MeasurableSpace I] [MeasurableSingletonClass I] :
    ∃ F : Family (Measure.count : Measure I) (A a).space K,
      ∀ i, Ready e (advance A a F i) (RingDevice.next C a (B i)) := by
  obtain ⟨T,t,p⟩ := h a
  let G i := B i * T
  have d : (∑ i, gram (G i)) = 1 :=
    (split_gram (O := fun _ => K) B T (by rw [complete,Matrix.one_mul])).trans t
  let F : Family (Measure.count : Measure I) (A a).space K := {
    op i := pull (G i)
    pos i := pull_positive _
    integrable _ := integrable_count_iff.mpr (hasSum_fintype _).summable
    complete := by
      rw [integral_count]
      funext j k
      simp only [pull_one,entries,Finset.sum_apply,← Matrix.sum_apply,d] }
  refine ⟨F,?_⟩
  intro i j
  by_cases ne : j = a
  · subst j
    rw [advance,Function.update_self,RingDevice.next,Function.update_self]
    refine ⟨(1 : Mat K),by simp [gram],?_⟩
    intro V u v
    have eq : pull (1 : Mat K) V = V := by
      change entries ((1 : Mat K)ᴴ * Matrix.of V * 1) = V
      rw [conjTranspose_one,one_mul,mul_one]; rfl
    change (A a).back (pull (B i * T) (pull (1 : Mat K) V)) _ _ =
      pull (B i * C a) V _ _
    rw [eq,← chain,← chain]
    exact p _ _ _
  rw [advance,Function.update_of_ne ne,RingDevice.next,Function.update_of_ne ne]
  exact h j

theorem simulate {x : E → ℝ} (h : RingDevice.Device e R C x)
    (A : Lab E K) (start : Ready e A C) : Tree.{0} e R A x := by
  induction h generalizing A with
  | stop C U =>
    have d : pay e R (effects A) U = pay e R (RingDevice.effects C) U := by
      funext j
      simp only [pay,intensity,reduced start]
    rw [← d]
    exact Tree.stop _ _
  | @act I _ C y a B complete _ ih =>
    letI : MeasurableSpace I := ⊤
    haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    obtain ⟨F,p⟩ := keep start a B complete
    rw [← integral_count]
    apply Tree.act (y := y) a F (measurable_of_finite _).aestronglyMeasurable
      Set.univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    exact fun i _ => ih i _ (p i)

theorem unpadded [Nonempty E] (R : RingHaar.Ring E) (X : Links E L) {x : E → ℝ} :
    Tree.{0} (basis R X) R (labs X) x ↔ Experiment R (RingPhysical.state R X) x := by
  rw [reduction]
  refine ⟨fun h => RingDevice.at_root.mpr (implement ?_),fun h => simulate h _ (begin_at R X)⟩
  simpa only [fresh] using h.finite

end RingPorts
