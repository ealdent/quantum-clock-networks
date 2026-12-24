import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Group

/- A dial with readings 0, 1, 2, ... and a system whose descriptions are
   related by a group G. A law assigns one group element to each pair
   of neighbouring readings. A frame relabels the system separately at
   every reading. The index is a dial label. Nothing here says that
   reading 0 happened first. -/
namespace Monodromy
variable {G : Type*} [Group G]

/-- Accumulated relation between reading 0 and reading k. -/
def run (u : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => u k * run u k

/-- The frame that carries the law u to the law u', started from h. -/
def frame (u u' : ℕ → G) (h : G) (k : ℕ) : G := run u' k * h * (run u k)⁻¹

/-- In the new frame every neighbouring pair obeys the other law. -/
theorem transport (u u' : ℕ → G) (h : G) (k : ℕ) :
    frame u u' h (k+1) * u k * (frame u u' h k)⁻¹ = u' k := by
  simp only [frame, run]
  group

/-- The frame is single valued on a dial with N readings exactly when
    h intertwines the two loop products. -/
theorem closes (u u' : ℕ → G) (h : G) (N : ℕ) :
    frame u u' h N = frame u u' h 0 ↔ run u' N * h = h * run u N := by
  simp only [frame, run, one_mul, inv_one, mul_one]
  constructor
  · intro e
    calc run u' N * h = run u' N * h * (run u N)⁻¹ * run u N := by group
      _ = h * run u N := by rw [e]
  · intro e
    rw [e]; group

/-- Any frame changes the accumulated relation by its two end values. -/
theorem accumulated (u u' g : ℕ → G)
    (step : ∀ k, u' k = g (k+1) * u k * (g k)⁻¹) (k : ℕ) :
    run u' k = g k * run u k * (g 0)⁻¹ := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run, ih, step k, run]; group

/-- On a closed dial the loop product can only change by conjugation. -/
theorem invariant (u u' g : ℕ → G) (N : ℕ)
    (step : ∀ k, u' k = g (k+1) * u k * (g k)⁻¹) (loop : g N = g 0) :
    run u' N = g 0 * run u N * (g 0)⁻¹ := by
  rw [accumulated u u' g step N, loop]

theorem run_one (k : ℕ) : run (fun _ => (1 : G)) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run, ih]

/-- Two laws on a closed dial are related by a single valued frame
    exactly when their loop products are conjugate. -/
theorem classification (u u' : ℕ → G) (N : ℕ) :
    (∃ g : ℕ → G, g N = g 0 ∧ ∀ k, u' k = g (k+1) * u k * (g k)⁻¹) ↔
      ∃ h : G, run u' N = h * run u N * h⁻¹ := by
  constructor
  · rintro ⟨g, loop, step⟩
    exact ⟨g 0, invariant u u' g N step loop⟩
  · rintro ⟨h, e⟩
    refine ⟨frame u u' h, (closes u u' h N).mpr ?_, fun k => (transport u u' h k).symm⟩
    rw [e]; group

/-- A dial that returns the system unchanged has a law equivalent to
    the law in which nothing changes between any two readings. -/
theorem frozen (u : ℕ → G) (N : ℕ) (m : run u N = 1) :
    ∃ g : ℕ → G, g N = g 0 ∧ ∀ k, g (k+1) * u k * (g k)⁻¹ = 1 := by
  obtain ⟨g, loop, step⟩ := (classification u (fun _ => 1) N).mpr
    ⟨1, by rw [run_one, m]; group⟩
  exact ⟨g, loop, fun k => (step k).symm⟩

variable {X : Type*} [MulAction G X]

/-- A history that obeys the law is determined by its value at one reading. -/
theorem solved (u : ℕ → G) (x : ℕ → X) (law : ∀ k, x (k+1) = u k • x k) (k : ℕ) :
    x k = run u k • x 0 := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [law k, ih, run, mul_smul]

/-- In the frame that undoes the accumulated relation every history of
    the law is constant. -/
theorem constant (u : ℕ → G) (x : ℕ → X) (law : ∀ k, x (k+1) = u k • x k) (k : ℕ) :
    (run u k)⁻¹ • x k = x 0 := by
  rw [solved u x law k, inv_smul_smul]

/-- A history closes after N readings exactly when its value at one
    reading is fixed by the loop product. -/
theorem stationary (u : ℕ → G) (x : ℕ → X) (law : ∀ k, x (k+1) = u k • x k) (N : ℕ) :
    x N = x 0 ↔ run u N • x 0 = x 0 := by
  rw [solved u x law N]

/-- The frame of `transport` carries histories of one law to histories
    of the other. -/
theorem history (u u' : ℕ → G) (h : G) (x : ℕ → X)
    (law : ∀ k, x (k+1) = u k • x k) (k : ℕ) :
    frame u u' h (k+1) • x (k+1) = u' k • (frame u u' h k • x k) := by
  rw [law k, ← mul_smul, ← mul_smul, ← transport u u' h k]
  congr 1
  group

#print axioms transport
#print axioms closes
#print axioms accumulated
#print axioms invariant
#print axioms classification
#print axioms frozen
#print axioms solved
#print axioms constant
#print axioms stationary
#print axioms history
end Monodromy
