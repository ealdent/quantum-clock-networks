import Formal.RingResult
import Formal.RingSixTable

/-!
Exact cost for six, with a positive gap even after randomization and
closure. The hypotheses concern the original ring and its cardinality.
All port, level, and normalized slice hypotheses have been discharged.
-/
noncomputable section
namespace RingSix
open RingObservation RingStation RingRun RingGraph RingResult RingScore Filter

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : RingHaar.Ring E)

theorem approaching {n : ℕ} {X : Links E (Fin n)} {x : ℕ → E → ℝ}
    (many : 2 ≤ Fintype.card E)
    (phys : ∀ i, RingLaboratory.Experiment R (RingPhysical.state R X) (x i))
    (lim : Tendsto x atTop (nhds (target E))) : Near (RingStation.basis R X) R := by
  intro ε pos
  let a := coeffScore E (Input (Fin n))
  have m : Tendsto (fun i => mean (x i)) atTop (nhds (optimum (Fintype.card E))) := by
    have h := (mean_cont.tendsto _).comp lim
    unfold target at h
    rw [constant] at h
    exact h
  have t : Tendsto (fun i => a * (optimum (Fintype.card E) - mean (x i))) atTop (nhds 0) := by
    simpa only [sub_self,mul_zero] using
      (tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := optimum (Fintype.card E))).sub m)
  obtain ⟨i,h⟩ := (t.eventually (gt_mem_nhds pos)).exists
  have u := RingDevice.at_root.mp ((RingLaboratory.reduction R X).mp (phys i))
  obtain ⟨V,T,H,s,o,trial,eq⟩ := u.run.fixed
  exact ⟨V,T,H,s,o,trial,by rw [trial.loss_root many,← eq]; exact h⟩

/-- At six stations three preassigned pairs cannot approach the joint optimum. -/
theorem excludes (size : Fintype.card E = 6) {k : ℕ} (low : k ≤ 3) :
    target E ∉ limits R k := by
  intro h
  obtain ⟨n,b,X,leg,x,e,t⟩ := (fixed_allocation R (by omega) k).mp h
  have ok : n ∈ sufficient R :=
    (fixed_allocation R (by omega) n).mpr ⟨n,le_rfl,X,leg,x,e,t⟩
  have z := RingResult.lower R (by omega) ok
  have eq : n = 3 := by omega
  subst n
  exact no_layout complete_table R X size leg (approaching R (by omega) e t)

end RingSix

namespace RingResult
open RingObservation RingStation RingRun RingGraph RingScore

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : RingHaar.Ring E)

theorem six (size : Fintype.card E = 6) : cost R = 4 := by
  have lo : ¬cost R ≤ 3 := fun h => RingSix.excludes R size h (minimum R (by omega))
  have hi := (bounds R (by omega)).2
  omega

theorem six_finite (size : Fintype.card E = 6) : finiteCost R = 4 := by
  have h := sandwich R (by omega)
  rw [six R size] at h
  omega

theorem six_threshold (size : Fintype.card E = 6) (k : ℕ) :
    (target E ∈ limits R k ↔ 4 ≤ k) ∧ (target E ∈ finiteScores R k ↔ 4 ≤ k) := by
  have a : target E ∈ limits R k → 4 ≤ k := fun h =>
    by_contra fun b => RingSix.excludes R size (by omega : k ≤ 3) h
  have b : 4 ≤ k → target E ∈ finiteScores R k := by
    intro hk
    obtain ⟨n,t,X,e,f⟩ := construction R (by omega)
    exact ⟨n,by omega,X,e,f⟩
  have c : target E ∈ finiteScores R k → target E ∈ limits R k :=
    fun h => subset_closure (subset_convexHull ℝ _ h)
  exact ⟨⟨a,c ∘ b⟩,⟨a ∘ c,b⟩⟩

/-- A single positive mean deficit for all subthreshold layouts, finite
protocols, mixtures and simultaneous score limits. -/
theorem six_gap (size : Fintype.card E = 6) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ≤ 3, ∀ x ∈ limits R k, mean x ≤ optimum (Fintype.card E) - δ := by
  have cl : IsClosed (limits R 3) := isClosed_closure
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp cl.isOpen_compl (target E)
    (RingSix.excludes R size (le_refl 3))
  have many : 2 ≤ Fintype.card E := by omega
  refine ⟨ε / Fintype.card E,by positivity,?_⟩
  intro k h x hx
  have sub : limits R k ⊆ limits R 3 := by
    apply closure_mono
    apply convexHull_mono
    rintro y ⟨n,d,X,e,p⟩
    exact ⟨n,d.trans h,X,e,p⟩
  have low : ε ≤ dist (target E) x := le_of_not_gt fun bad =>
    ball (Metric.mem_ball.mpr ((dist_comm x _).symm ▸ bad)) (sub hx)
  rw [le_sub_comm,div_le_iff₀ (by positivity),mul_comm]
  exact low.trans (distance R many hx)

/-- Compare with the best unrestricted POVM directly on the two-qubit probes. -/
theorem six_physical_gap (size : Fintype.card E = 6) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≤ 3, ∀ X : Links E (Fin n), legal X →
      ∀ y, IsGreatest (RingBenchmark.joint R X) y →
        ∀ x, RingLaboratory.Experiment R (RingPairs.input R X) x → mean x ≤ mean y - δ := by
  obtain ⟨δ,d,h⟩ := six_gap R size
  refine ⟨δ,d,?_⟩
  intro n low X leg y top x p
  have att : x ∈ finiteScores R n := by
    rw [occupation]
    exact ⟨n,le_rfl,X,leg,p⟩
  rw [top.unique (greatest R X (by omega))]
  unfold target
  rw [constant]
  exact h n low x (subset_closure (subset_convexHull ℝ _ att))

theorem through_six (lo : 3 ≤ Fintype.card E) (hi : Fintype.card E ≤ 6) :
    cost R = Fintype.card E - 2 ∧ finiteCost R = Fintype.card E - 2 := by
  rcases hi.eq_or_lt with h|h
  · rw [six R h,six_finite R h,h]
    exact ⟨rfl,rfl⟩
  exact ⟨small R lo (by omega),small_finite R lo (by omega)⟩

end RingResult
