import ClockFlow.SnapshotChoice

/-! Symmetrization keeps both endpoints and the mean of every
symmetric test. It therefore suffices to consider unordered pairs. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}

def unordered (w : I → I → ℝ) := ∀ i j, w i j=w j i

theorem optimal (d : I → E) (p : I → ℝ) (h : ∀ i, 0≤p i) {f : I → I → ℝ}
    (q : unordered f) :
    ∃ w, Law d p w ∧ unordered w ∧ ∀ v, Law d p v → mean w f ≤ mean v f := by
  classical
  have c : Continuous (fun w => mean w f) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).mul continuous_const
  obtain ⟨u,a,m⟩ := (Law.compact d p).exists_isMinOn
    ⟨_,static_law d h⟩ c.continuousOn
  have t : mean (fun i j => u j i) f=mean u f := by
    rw [mean,mean,sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [q j i]
  refine ⟨_,a.mix_ok a.flip (t:=1/2) (by constructor <;> norm_num),?_,?_⟩
  · intro i j
    rw [mix,mix]
    ring
  intro v b
  rw [mix_mean,t]
  linarith [show mean u f ≤ mean v f from m b]

def equalMark [DecidableEq B] (b : I → B) (i j : I) : ℝ := if b i=b j then 1 else 0

omit [Fintype I] in
theorem symmetric_mark [DecidableEq B] (b : I → B) : unordered (equalMark b) := by
  intro i j
  simp [equalMark,eq_comm]

theorem mean_still [DecidableEq I] (p : I → ℝ) (f : I → I → ℝ) :
    mean (still p) f = ∑ i, p i*f i i := by
  simp [mean,still,ite_mul]

end ClockFlow.Snapshot
