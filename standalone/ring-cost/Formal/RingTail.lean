import Formal.RingMachine

/-!
Convergence of stopped scores. Their increments are bounded by the
probability of newly completed records. Adding cumulative probability
makes each score monotone and bounded. This also gives a finite-depth
error certificate using the actual probability of noncompletion.
-/
noncomputable section
namespace RingMachine
open MeasureTheory RingObservation RingGram RingRun RingAffine RingMemory
open RingEncoding RingCosine RingForest RingBorn RingMass Filter Topology

variable {V E K J : Type} [Fintype E] [DecidableEq E] [Fintype J]
    [Fintype K] {e : Basis E J K} {R : RingHaar.Ring E} {D : Machine V E K}

theorem controlled (reg : Regular D e R) (n : ℕ) (v : V) :
    0 ≤ mass D e R n v ∧ mass D e R n v ≤ weight e R (M D v) ∧
      ∀ i, |score D e R n v i| ≤ mass D e R n v := by
  induction n generalizing v with
  | zero =>
    cases h : D.atRecord v with
    | inl U =>
      rw [(halt D h e R _).1,(halt D h e R _).2]
      exact ⟨nonneg _ _ (ok _),le_rfl,stop _ _ (ok _) U⟩
    | inr d =>
      rw [(pending D h e R).1,(pending D h e R).2]
      exact ⟨le_rfl,nonneg _ _ (ok _),fun _ => by simp⟩
  | succ n ih =>
    cases h : D.atRecord v with
    | inl U =>
      rw [(halt D h e R _).1,(halt D h e R _).2]
      exact ⟨nonneg _ _ (ok _),le_rfl,stop _ _ (ok _) U⟩
    | inr d =>
      rw [(step D h e R n).1,(step D h e R n).2]
      obtain ⟨tot,eq⟩ := law D d e R
      obtain ⟨mm,ms⟩ := reg v d h n
      have int := tot.mono' mm (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (ih _).1]; exact (ih _).2.1)
      have u (i : E) : Integrable (fun w => score D e R n (d.next w) i) d.μ :=
        int.mono' ((continuous_apply i).comp_aestronglyMeasurable ms)
          (Eventually.of_forall fun _ => (ih _).2.2 _)
      refine ⟨integral_nonneg (fun w => (ih _).1),
        (integral_mono int tot fun _ => (ih _).2.1).trans_eq eq,?_⟩
      intro i
      rw [eval_integral (f := fun w => score D e R n (d.next w)) u]
      exact abs_integral_le_integral_abs.trans
        (integral_mono (u i).abs int fun _ => (ih _).2.2 _)

theorem sums (reg : Regular D e R) {v : V} {d} (h : D.atRecord v = .inr d)
    (n : ℕ) :
    Integrable (fun w => mass D e R n (d.next w)) d.μ ∧
    Integrable (fun w => score D e R n (d.next w)) d.μ := by
  obtain ⟨mm,ms⟩ := reg v d h n
  have int := (law D d e R).1.mono' mm (Eventually.of_forall fun w => by
    obtain ⟨nn,le,_⟩ := controlled reg n (d.next w)
    rw [Real.norm_of_nonneg nn]
    exact le)
  exact ⟨int,integrable_pi_iff.mpr fun i =>
    int.mono' ((continuous_apply i).comp_aestronglyMeasurable ms)
      (Eventually.of_forall fun _ => (controlled reg n _).2.2 i)⟩

theorem increment (reg : Regular D e R) {n m : ℕ} (le : n ≤ m) (v : V) (i : E) :
    |score D e R m v i - score D e R n v i| ≤ mass D e R m v - mass D e R n v := by
  cases h : D.atRecord v with
  | inl U =>
    simp only [(halt D h e R _).1,(halt D h e R _).2,sub_self,abs_zero,le_refl]
  | inr d =>
    induction n generalizing m v with
    | zero =>
      rw [(pending D h e R).1,(pending D h e R).2,Pi.zero_apply,sub_zero,sub_zero]
      exact (controlled reg m v).2.2 _
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨a,b⟩ := sums reg h m
        obtain ⟨c,f⟩ := sums reg h n
        rw [(step D h e R m).1,(step D h e R n).1,
          (step D h e R m).2,(step D h e R n).2,eval_integral b.eval,eval_integral f.eval,
          ← integral_sub (b.eval i) (f.eval i),← integral_sub a c]
        apply abs_integral_le_integral_abs.trans
        apply integral_mono ((b.eval i).sub (f.eval i)).abs (a.sub c)
        intro w
        cases z : D.atRecord (d.next w) with
        | inl U =>
          simp only [Pi.sub_apply,(halt D z e R _).1,(halt D z e R _).2,sub_self,abs_zero,le_refl]
        | inr _ => exact ih (by omega) (d.next w) _ z

def finished (D : Machine V E K) (e : Basis E J K) (R : RingHaar.Ring E) (v : V) :=
  ⨆ n, mass D e R n v
def result (D : Machine V E K) (e : Basis E J K) (R : RingHaar.Ring E) (v : V) (i : E) :=
  (⨆ n, mass D e R n v + score D e R n v i) - finished D e R v

variable [Nonempty E]

theorem finishes (reg : Regular D e R) (v : V) :
    Tendsto (fun n => mass D e R n v) atTop (𝓝 (finished D e R v)) := by
  apply tendsto_atTop_ciSup
  · intro m n le
    exact sub_nonneg.mp ((abs_nonneg _).trans (increment reg le v (Classical.arbitrary E)))
  · exact ⟨weight e R (M D v),by rintro _ ⟨n,rfl⟩; exact (controlled reg n v).2.1⟩

theorem converges (reg : Regular D e R) (v : V) :
    Tendsto (fun n => score D e R n v) atTop (𝓝 (result D e R v)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  let f n := mass D e R n v + score D e R n v i
  have mono : Monotone f := by
    intro m n le
    have d := (abs_le.mp (increment reg le v i)).1
    unfold f
    linarith
  have bdd : BddAbove (Set.range f) := by
    refine ⟨2 * weight e R (M D v),?_⟩
    rintro _ ⟨n,rfl⟩
    have d := (controlled reg n v).2
    unfold f
    linarith [(abs_le.mp (d.2 i)).2,d.1]
  simpa only [f,add_sub_cancel_left,result] using (tendsto_atTop_ciSup mono bdd).sub (finishes reg v)

theorem tail (reg : Regular D e R) (v : V) (n : ℕ) (i : E) :
    |result D e R v i - score D e R n v i| ≤ finished D e R v - mass D e R n v := by
  have lim := tendsto_pi_nhds.mp (converges reg v) i
  exact le_of_tendsto_of_tendsto (lim.sub tendsto_const_nhds).abs
    ((finishes reg v).sub tendsto_const_nhds) ((eventually_ge_atTop n).mono fun _ h =>
      increment reg h v i)

theorem tail_at_root [DecidableEq K] [DecidableEq J] [Nonempty J]
    (reg : Regular D e R) {v : V} (start : effects (D.lab v) = identity E K)
    (n : ℕ) (i : E) : |result D e R v i - score D e R n v i| ≤ 1 - mass D e R n v := by
  have upper : finished D e R v ≤ weight e R (M D v) :=
    le_of_tendsto (finishes reg v) (Eventually.of_forall fun k => (controlled reg k v).2.1)
  rw [M,start,RingMass.root] at upper
  exact (tail reg v n i).trans (sub_le_sub_right upper _)

end RingMachine
