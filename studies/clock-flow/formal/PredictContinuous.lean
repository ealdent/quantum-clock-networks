import ClockFlow.PredictBorn
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Connected.Clopen

/-! A connected family of settings cannot move a majority from
one sharp zone to another without losing the majority somewhere.
There is no assumption of continuity of the predictions. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Type*}

variable {K : Type*} [TopologicalSpace K] {R : Readings L E} {x : K → E} {f : K → L}

def majority (R : Readings L E) (x : K → E) (f : K → L) :=
  ∀ k, ∃ y, R.zone (f k) y ∧ √2/2 < inner ℝ (x k) y

theorem majority.open_preimage (m : majority R x f) (h : Continuous x) (a : ∀ k, ‖x k‖=1)
    (s : Set L) : IsOpen (f ⁻¹' s) := by
  rw [isOpen_iff_forall_mem_open]
  intro k p
  obtain ⟨y,b,d⟩ := m k
  refine ⟨{t | √2/2 < inner ℝ (x t) y},?_,
    isOpen_lt continuous_const (h.inner continuous_const),d⟩
  intro t e
  have q : f t=f k := by
    obtain ⟨z,c,u⟩ := m t
    by_contra n
    exact distinct (a t) (R.unit c) (R.unit b) u e (R.orth n c b)
  exact Set.mem_preimage.mpr (q.symm ▸ (show f k ∈ s from p))

theorem majority.constant [PreconnectedSpace K] (m : majority R x f) (h : Continuous x)
    (a : ∀ k, ‖x k‖=1) (s t : K) : f s=f t := by
  have b : IsClopen (f ⁻¹' {f t}) :=
    ⟨isOpen_compl_iff.mp (m.open_preimage h a ({f t} : Set L)ᶜ),m.open_preimage h a _⟩
  have p : f ⁻¹' {f t} = Set.univ := b.eq_univ ⟨t,rfl⟩
  exact (show s ∈ f ⁻¹' {f t} from p.symm ▸ Set.mem_univ s)

theorem majority.no_change [PreconnectedSpace K] {i : L} {k : K}
    (P : Sharp R) (p : ∀ s, 1/2 < born P (f s) (x s)) (h : Continuous x)
    (a : ∀ s, ‖x s‖=1) (b : R.zone i (x k)) (t : K) : f t=i := by
  have m : majority R x f := by
    intro s
    apply (witness P (by positivity)).mp
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [p s]
  rw [m.constant h a t k]
  obtain ⟨y,c,d⟩ := m k
  by_contra e
  rw [R.orth (Ne.symm e) b c] at d
  exact (not_lt.mpr (by positivity)) d

end ClockFlow.SharpPrediction
