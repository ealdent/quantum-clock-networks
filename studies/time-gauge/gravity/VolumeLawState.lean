import VolumeLawBound

/-! # Normalized volume probes, allowing arbitrary spatial states
No countable additivity or continuity of a positive unital functional
is needed for the basic bound on the two readings. -/

noncomputable section
namespace ADM.VolumeLaw
open Real Set TorusSpace
set_option maxHeartbeats 950000

structure State where
  read : R →ₗ[ℝ] ℝ
  one : read 1 = 1
  positive : ∀ f, (∀ x, 0 ≤ eval x f) → 0 ≤ read f

namespace State

def atPoint (x : Point) : State where
  read := (eval x).toLinearMap
  one := map_one (eval x)
  positive _ h := h x

def push {u : ℝ} (hu : |u| < 1) (a : ℝ) (m : State) : State where
  read := m.read.comp (pull hu a)
  one := by rw [LinearMap.comp_apply,pull_one,m.one]
  positive f h := m.positive _ fun x => h _

theorem push_apply {u : ℝ} (hu : |u| < 1) (a : ℝ) (m : State) (f : R) :
    (push hu a m).read f = m.read (pull hu a f) := rfl

@[ext] theorem ext {m n : State} (h : ∀ f, m.read f = n.read f) : m = n := by
  cases m
  cases n
  congr 1
  exact LinearMap.ext h

theorem push_inverse {u : ℝ} (hu : |u| < 1) (a : ℝ) (m : State) :
    push (neg_valid hu) a (push hu a m) = m := by
  ext f
  rw [push_apply,push_apply,pull_inverse]

theorem le (m : State) {f : R} {c : ℝ} (h : ∀ x, eval x f ≤ c) : m.read f ≤ c := by
  have k := m.positive (c • (1:R) - f) fun x => by
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact sub_nonneg.mpr (h x)
  rwa [map_sub,map_smul,m.one,smul_eq_mul,mul_one,sub_nonneg] at k

theorem abs_le (m : State) {f : R} {c : ℝ} (h : ∀ x, |eval x f| ≤ c) : |m.read f| ≤ c := by
  have k := m.le (f := -f) (c := c) fun x => by
    rw [map_neg]
    exact neg_le.mpr (_root_.abs_le.mp (h x)).1
  rw [map_neg] at k
  exact _root_.abs_le.mpr ⟨neg_le.mp k,m.le fun x => (_root_.abs_le.mp (h x)).2⟩

end State

inductive Probe | east | north
open Probe

def phase : Probe → ℝ
  | east => 0
  | north => π/2

def test : Probe → R
  | east => cs 0
  | north => sn 0

theorem test_bounded (i : Probe) (m : State) : |m.read (test i)| ≤ 1 := by
  apply m.abs_le
  intro x
  cases i
  · exact abs_cos_le_one _
  · exact abs_sin_le_one _

def diff {u : ℝ} (hu : |u| < 1) (i : Probe) := pull hu (phase i) (test i) - test i

def gap {u : ℝ} (hu : |u| < 1) (m : State) (i : Probe) :=
  (State.push hu (phase i) m).read (test i) - m.read (test i)

theorem gap_eq {u : ℝ} (hu : |u| < 1) (m : State) (i : Probe) :
    gap hu m i = m.read (diff hu i) := by rw [gap,diff,map_sub,State.push_apply]

theorem diff_eval {u : ℝ} (hu : |u| < 1) (i : Probe) (x : Point) :
    eval x (diff hu i) = drift u (eval x (test i)) := by
  rw [diff,map_sub,pull_eval]
  cases i
  · exact drift_cos hu _
  · exact drift_sin hu _

def surplus {u : ℝ} (hu : |u| < 1) :=
  diff hu east + diff hu north - (2*floorBound u) • (1:R)

theorem surplus_eval {u : ℝ} (hu : |u| < 1) (x : Point) :
    eval x (surplus hu) = drift u (cos (x 0)) + drift u (sin (x 0)) - 2*floorBound u := by
  rw [surplus,map_sub,map_add,map_smul,map_one,smul_eq_mul,mul_one,diff_eval,diff_eval]
  rfl

theorem surplus_nonneg {u : ℝ} (hp : 0 < u) (hu : |u| < 1) (x : Point) :
    0 ≤ eval x (surplus hu) := by rw [surplus_eval,sub_nonneg]; exact bound hp hu _

theorem surplus_pos {u : ℝ} (hp : 0 < u) (hu : |u| < 1) :
    0 < eval 0 (surplus hu) := by rw [surplus_eval,sub_pos]; exact bound_strict_zero hp

theorem surplus_eq {u : ℝ} (hu : |u| < 1) (m : State) :
    m.read (surplus hu) = gap hu m east + gap hu m north - 2*floorBound u := by
  rw [gap_eq,gap_eq,surplus,map_sub,map_add,map_smul,m.one,smul_eq_mul,mul_one]

theorem total {u : ℝ} (hp : 0 < u) (hu : |u| < 1) (m : State) :
    2*floorBound u ≤ gap hu m east + gap hu m north := by
  have h := m.positive _ (surplus_nonneg hp hu)
  rwa [surplus_eq,sub_nonneg] at h

def loss {u : ℝ} (hu : |u| < 1) (m : State) := max |gap hu m east| |gap hu m north|

theorem loss_lower {u : ℝ} (hp : 0 < u) (hu : |u| < 1) (m : State) :
    floorBound u ≤ loss hu m := by
  have h := total hp hu m
  unfold loss
  exact le_max_iff.mpr (by
    by_cases k : floorBound u ≤ gap hu m east
    · exact Or.inl (k.trans (le_abs_self _))
    · exact Or.inr (le_trans (by linarith : floorBound u ≤ gap hu m north) (le_abs_self _)))

def corner : State := State.atPoint ![π/4,0,0]

theorem corner_test (i : Probe) : eval ![π/4,0,0] (test i) = w := by
  cases i
  · rfl
  · exact sin_pi_div_four.trans w_eq.symm

theorem corner_gap {u : ℝ} (hu : |u| < 1) (i : Probe) :
    gap hu corner i = floorBound u := by
  rw [gap_eq]
  change eval ![π/4,0,0] (diff hu i) = _
  rw [diff_eval,corner_test,drift_w]

theorem minimax {u : ℝ} (hp : 0 < u) (hu : |u| < 1) :
    IsLeast (Set.range (loss hu)) (floorBound u) := by
  refine ⟨⟨corner,?_⟩,?_⟩
  · rw [loss,corner_gap,corner_gap,max_self,abs_of_pos (floor_pos hp hu)]
  · rintro _ ⟨m,rfl⟩
    exact loss_lower hp hu m

#print axioms State.push_inverse
#print axioms test_bounded
#print axioms total
#print axioms minimax
end ADM.VolumeLaw
