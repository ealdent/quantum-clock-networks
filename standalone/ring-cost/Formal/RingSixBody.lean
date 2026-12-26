import Formal.RingSixCalibrate
import Formal.RingSixLevel
import Formal.RingLocal

/-!
Compact sets for the level argument. Terminal points remember the full
effect on all input strings and the energy. A prefix must also be a
product of local Gram matrices. Both constraints survive a local split.
-/
noncomputable section
namespace RingSix
open RingObservation RingGram RingProduct RingGap RingForest RingAffine Matrix

abbrev Sample (E I : Type) := Local E I ℂ × (E → Circle)

variable {E S I : Type} [Fintype E] [DecidableEq E] [Fintype S] [Fintype I]
    {B : Basis E S I}

def output (U : E → Circle) : Report E := ⟨fun i => ↑(U i),fun _ => Circle.norm_coe _⟩
def endpoint (B : Basis E S I) (x : Sample E I) :=
  pureData x.1 (energy (signal B x.1) (output x.2))
def leaves (B : Basis E S I) :=
  endpoint B '' (Metric.closedBall 0 1 ×ˢ Set.univ)
def asStack (G : ArrayAt E I ℂ) : Stack E I := stack (fun i => gram (Matrix.of (G i)))
def interior (B : Basis E S I) : Set (Datum E I) :=
  convexHull ℝ (leaves B) ∩ {x | x.1 ∈ asStack '' Metric.closedBall 0 1}
def ideal (D : Screen B) :=
  {x ∈ {x ∈ leaves B | energyAt x = 0} | D.scatter x = 0}

omit [DecidableEq E] in
theorem stack_cont : Continuous (asStack (E := E) (I := I)) := by
  unfold asStack stack joint
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [of_apply,gram_apply]
  fun_prop

omit [Fintype I] in
theorem endpoint_cont (B : Basis E S I) : Continuous (endpoint B) := by
  have s (x) : Continuous (fun u : Sample E I => signal B u.1 x) := by
    unfold signal reduceBra
    fun_prop
  have r (x) : Continuous (fun u : Sample E I => response (signal B u.1) x) := by
    simp only [response,central]
    split
    · exact ((s _).add (s _)).div_const _
    exact s _
  unfold endpoint pureData
  apply Continuous.prodMk
  · refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [stack,joint,of_apply,RingObservation.rank,pure_apply]
    fun_prop
  unfold energy error output
  refine continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun z _ =>
    continuous_const.mul (((r z).sub (Continuous.mul ?_ (r (z.erase i)))).norm.pow 2)))
  exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

theorem leaves_compact (B : Basis E S I) : IsCompact (leaves B) :=
  ((isCompact_closedBall _ _).prod isCompact_univ).image (endpoint_cont B)

theorem interior_compact (B : Basis E S I) : IsCompact (interior B) :=
  (compact_hull (leaves_compact B)).inter_right
    (((isCompact_closedBall _ _).image stack_cont).isClosed.preimage continuous_fst)

theorem end_mem (B : Basis E S I) (v : Rows E I) (U : Report E)
    (ok : ∀ i, BlockOK (rank v i)) :
    pureData v (energy (signal B v) U) ∈ leaves B := by
  let u : E → Circle := fun i => ⟨U.value i,mem_sphere_zero_iff_norm.mpr (U.unit i)⟩
  refine ⟨(v,u),⟨?_,Set.mem_univ _⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (RingPure.entries (ok i))

omit [DecidableEq E] in
theorem block_image {M : States E I} (h : ∀ i, BlockOK (M i)) :
    stack M ∈ asStack '' Metric.closedBall 0 1 := by
  choose G g using fun i => RingGram.factor (h i).positive
  refine ⟨fun i j k => G i j k,?_,?_⟩
  · simp only [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    have a := (diag_le (h i).positive k).trans (h i).bound
    rw [g,gram_diag] at a
    have d := Finset.single_le_sum (f := fun j => ‖G i j k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith
  exact congrArg stack (funext fun i => (g i).symm)

theorem leaves_nonneg (x) (m : x ∈ leaves B) : 0 ≤ energyAt x := by
  obtain ⟨y,_,rfl⟩ := m
  exact energy_nonneg _ _

theorem ideal_row [Nonempty E] [Nonempty S] {x : Datum E I} (m : x ∈ leaves B)
    (h : energyAt x = 0) :
    ∃ v c, x = pureData v 0 ∧ LevelRow B v c := by
  obtain ⟨⟨v,U⟩,_,rfl⟩ := m
  change energy (signal B v) (output U) = 0 at h
  obtain ⟨c,p⟩ := raw_level h
  exact ⟨v,c,by simp [endpoint,h],p⟩

omit [Fintype I] in
theorem stack_mix {i : E} {M N : States E I} (c : Change i M N) (t : ℝ) :
    stack (mix t M N) = mix t (stack M) (stack N) := by
  funext x y
  exact product_mix Finset.univ (Function.Embedding.refl E) x y c t

variable {V : Type} {T : History V} {M : V → States E I} {s : V → ℝ}

def record (B : Basis E S I) (M : V → States E I) (s : V → ℝ) (i : V) : Datum E I :=
  (stack (M i),loss B M s i)

variable [DecidableEq I] [Nonempty I] [Nonempty E]
    {R : RingHaar.Ring E} {o : V} (u : Trial B R T M s o)
include u

theorem end_record (i) (m : T.terminal i) : record B M s i ∈ leaves B := by
  obtain ⟨v,U,h,z⟩ := u.loss_last i m
  unfold record
  rw [z,h]
  exact end_mem _ _ _ (h ▸ u.process.ok i)

omit [Nonempty I] [Nonempty E] in
theorem fair_record (a : Test E I) : T.Fair (fun i => a (record B M s i)) := by
  let f (P : States E I) := a (stack P,0)
  have F : Separate f := by
    intro i X Y d t
    unfold f
    rw [stack_mix d]
    have z : (mix t (stack X) (stack Y), (0:ℝ)) =
        mix t (stack X,(0:ℝ)) (stack Y,0) := by
      exact Prod.ext rfl (mix_const _ _).symm
    rw [z]
    simp only [mix,map_add,map_smul,smul_eq_mul]
  have e : (fun i => a (record B M s i)) =
      fun i => f (M i) + a (0,1) * loss B M s i := by
    funext i
    have w : record B M s i = (stack (M i),0) + loss B M s i • ((0,1) : Datum E I) := by
      ext <;> simp [record]
    rw [w,map_add,map_smul,smul_eq_mul,mul_comm]
  rw [e]
  exact T.add (u.process.fair f F) (T.mul _ u.fair_loss)

theorem local_segment (i j) (h : T.next i j) (t : ℝ) (p : 0 ≤ t) (n : t ≤ 1) :
    segmentAt t (record B M s i) (record B M s j) ∈ interior B := by
  have k := hull_history _ (leaves_compact B) (fair_record u) (end_record u)
  refine ⟨convex_convexHull ℝ _ (k i) (k j) (sub_nonneg.mpr n) p (sub_add_cancel _ _),?_⟩
  obtain ⟨a,r⟩ := u.process.step i
  change mix t (stack (M i)) (stack (M j)) ∈ asStack '' Metric.closedBall 0 1
  rw [← stack_mix (r j h)]
  exact block_image fun l => RingLocal.block_mix (u.process.ok _ _) (u.process.ok _ _) p n

end RingSix
