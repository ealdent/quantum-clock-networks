import Formal.RingLocal
import Formal.RingLimit

/-!
From local rank-one effects to a bounded terminal row. Calibration is
allowed to use independent unit phases on each input of each laboratory.
Every full-space test, including the satellite swaps, is unchanged.
-/
noncomputable section
namespace RingPure
open RingRows RingLimit RingGram RingBell RingTensor RingCorners

def density (v : Row) : Data :=
  (fun x => pureBlock (v.1.1 x), fun x => pureBlock (v.1.2.1 x),
   fun y => pureBlock (fun i : Legs => v.1.2.2 y i.1 i.2), power v.2.1, power v.2.2)

def dim : Mode → ℕ
  | .single => Fintype.card Bit
  | .double => Fintype.card Legs

def weight (m : Mode) : ℂ := ↑(Real.sqrt (1 / (dim m : ℝ)))

theorem weight_le (m : Mode) : ‖weight m‖ ≤ 1 := by
  rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_le_one]
  cases m <;> norm_num [dim, Bit, Legs]

theorem hub_pure (m : Mode) (v : Row) (x y : Four) :
    hub m (density v) x y = ‖raw m v.1 x y * weight m‖^2 := by
  cases m
  · simp only [hub, density, A, C, bell_pure, Fin.sum_univ_two, raw, RingTensor.dot, weight, dim]
  · simp only [hub, density, A, C, B, tensor_pure, bell_pure, Fintype.sum_prod_type, raw,
      bil, weight, dim]
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

structure Rotation where
  a : Four → ℂ
  c : Four → ℂ
  b : Bit → ℂ
  ua : ∀ x, ‖a x‖ = 1
  uc : ∀ x, ‖c x‖ = 1
  ub : ∀ x, ‖b x‖ = 1

def phase (m : Mode) (R : Rotation) (x y : Four) : ℂ :=
  match m with
  | .single => R.a x * R.c y
  | .double => R.a (pair (hi y) (hi x)) * R.c (pair (hi y) (lo x)) * R.b (lo y)

theorem phase_norm (m : Mode) (R : Rotation) (x y : Four) :
    ‖phase m R x y‖ = 1 := by cases m <;> simp [phase,R.ua,R.uc,R.ub]

def rotate (m : Mode) (R : Rotation) (v : Row) : Row :=
  ((fun x i => R.a x * v.1.1 x i * weight m,
    fun x i => R.c x * v.1.2.1 x i,
    fun y i j => R.b y * v.1.2.2 y i j),v.2.1,v.2.2)

theorem rotate_raw (m : Mode) (R : Rotation) (v : Row) (x y : Four) :
    raw m (rotate m R v).1 x y = phase m R x y * (raw m v.1 x y * weight m) := by
  cases m
  · simp only [rotate,raw,phase,RingTensor.dot]
    ring
  · simp only [rotate,raw,phase,bil,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem rotate_amp (m : Mode) (R : Rotation) (v : Row) (x y : Four) :
    amp m (rotate m R v) x y = phase m R x y * (amp m v x y * weight m) := by
  unfold amp
  rw [rotate_raw]
  simp only [rotate]
  ring

theorem born_pure (m : Mode) (R : Rotation) (v : Row) :
    born m (density v) = leaf m (rotate m R v) := by
  funext z w
  unfold born tests leaf
  simp only [tests, power, hub_pure, rotate_raw, norm_mul, phase_norm, one_mul]
  rfl

theorem entries {I : Type*} [Fintype I] {u : I → ℂ} (h : BlockOK (pureBlock u)) (i : I) :
    ‖u i‖ ≤ 1 := by
  have b := (diag_le h.positive i).trans h.bound
  rw [pure_diag] at b
  nlinarith

theorem in_box (m : Mode) (R : Rotation) {v : Row} (h : Valid (density v)) :
    rotate m R v ∈ Metric.closedBall (0 : Row) 1 := by
  simp only [Metric.mem_closedBall,dist_zero_right,rotate,Prod.norm_def,max_le_iff,
    pi_norm_le_iff_of_nonneg (zero_le_one : (0:ℝ) ≤ 1)]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x i
    rw [norm_mul, norm_mul, R.ua, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (weight_le m)).trans
      (entries (u := v.1.1 x) (h.a x) i)
  · intro x i
    rw [norm_mul, R.uc, one_mul]
    exact entries (u := v.1.2.1 x) (h.c x) i
  · intro y i j
    rw [norm_mul, R.ub, one_mul]
    exact entries (u := fun z : Legs => v.1.2.2 y z.1 z.2) (h.b y) (i,j)
  · intro i j
    have d : ‖v.2.1 i j‖^2 ≤ 1 := (h.p i j).2
    nlinarith
  · intro i j
    have d : ‖v.2.2 i j‖^2 ≤ 1 := (h.q i j).2
    nlinarith

theorem allowed_pure (m : Mode) (R : Rotation) {v : Row} (h : Valid (density v)) :
    rotate m R v ∈ allowed m := by
  refine ⟨in_box m R h,?_⟩
  change leaf m (rotate m R v) left left ≤ 1 ∧ leaf m (rotate m R v) right right ≤ 1
  rw [← born_pure]
  exact ⟨(born_ok h m _ _).2, (born_ok h m _ _).2⟩

end RingPure
