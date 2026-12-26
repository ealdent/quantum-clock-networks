import Line
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Order

/- A line of readings and the symmetries of space and time. -/
namespace Turn
open Set Topology

/-! ## A line has no turns -/

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {M : X → X → X → Prop}

/-- **A steady rule respects every symmetry of the dial.** This is not
    assumed: a rule that did not would give a second steady rule, and there
    is only one. -/
theorem respects (s : Line.Steady (· ≠ ·) M) (φ : X ≃ₜ X) (x y z : X) :
    M (φ x) (φ y) (φ z) ↔ M x y z :=
  (s.pull (e := φ) φ.continuous fun _ _ => φ.injective.ne_iff).unique s x y z

/-- **A turn that is nothing when done four times is nothing when done
    twice.** So a line has no half-turns. -/
theorem four (s : Line.Steady (· ≠ ·) M) (φ : X ≃ₜ X) (h : ∀ x, φ (φ (φ (φ x))) = x) (x : X) :
    φ (φ x) = x := by
  by_contra ne
  have r := fun a b c => (respects s φ a b c).mpr
  have h1 : x ≠ φ x := fun e => ne (by rw [← e, ← e])
  have h2 : φ x ≠ φ (φ x) := φ.injective.ne h1
  have h3 : φ (φ x) ≠ φ (φ (φ x)) := φ.injective.ne h2
  obtain ⟨o, betw, _⟩ := s.line
  letI := o
  have key : ∀ a b c, M a b c → (a < b ∧ b < c) ∨ (c < b ∧ b < a) := fun a b c => (betw a b c).mp
  rcases s.some h1 h2 (Ne.symm ne) with m | m | m
  all_goals
    have m1 := r _ _ _ m
    have m2 := r _ _ _ m1
    have m3 := r _ _ _ m2
    simp only [h] at m1 m2 m3
    rcases key _ _ _ m with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases key _ _ _ m1 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      rcases key _ _ _ m2 with ⟨e, f⟩ | ⟨e, f⟩ <;> rcases key _ _ _ m3 with ⟨g, k⟩ | ⟨g, k⟩ <;> order

variable {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- The symmetries that leave every reading as it is. -/
def still (G X : Type*) [Group G] [MulAction G X] : Subgroup G := (MulAction.toPermHom G X).ker

omit [TopologicalSpace X] [PreconnectedSpace X] [ContinuousConstSMul G X] in
theorem mem_still {g : G} : g ∈ still G X ↔ ∀ x : X, g • x = x := by
  rw [still, MonoidHom.mem_ker, Equiv.ext_iff]; rfl

instance : (still G X).Normal := MonoidHom.normal_ker _

theorem half (s : Line.Steady (· ≠ ·) M) {g : G} (h : g ^ 4 = 1) : g * g ∈ still G X :=
  mem_still.mpr fun x => by
    have := four s (Homeomorph.smul g) (fun x => by
      show g • g • g • g • x = x
      rw [smul_smul, smul_smul, smul_smul, show g * g * g * g = g ^ 4 by rw [pow_succ, pow_succ, pow_succ, pow_one], h, one_smul]) x
    rw [mul_smul]; exact this

omit [TopologicalSpace X] [PreconnectedSpace X] [ContinuousConstSMul G X] in
/-- **What a half-turn reverses cannot be seen.** -/
theorem reversed {h t : G} (hh : h ∈ still G X) (rev : h * t * h⁻¹ = t⁻¹) : t * t ∈ still G X := by
  have h1 : t * h * t⁻¹ ∈ still G X := (inferInstance : (still G X).Normal).conj_mem h hh t
  have h2 := (still G X).mul_mem h1 ((still G X).inv_mem hh)
  have : t * h * t⁻¹ * h⁻¹ = t * t := by
    have := congrArg (·⁻¹) rev
    simp only [mul_inv_rev, inv_inv] at this
    rw [mul_assoc, mul_assoc, this]
  rwa [this] at h2

/-! ## The symmetries of space and time, with a speed of light -/

/-- A change of place, time, direction or velocity, as a matrix acting on
    (t, x, y, z, 1). -/
abbrev Moves := (Matrix (Fin 5) (Fin 5) ℝ)ˣ

/-- Entry by entry. -/
macro "entries" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]))

/-- A shift in time and space. -/
def S (t x y z : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, t; 0, 1, 0, 0, x; 0, 0, 1, 0, y; 0, 0, 0, 1, z; 0, 0, 0, 0, 1]
/-- A rotation about the z axis. -/
noncomputable def Z (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, Real.cos θ, -Real.sin θ, 0, 0; 0, Real.sin θ, Real.cos θ, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
/-- A rotation about the x axis. -/
noncomputable def A (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, Real.cos θ, -Real.sin θ, 0; 0, 0, Real.sin θ, Real.cos θ, 0; 0, 0, 0, 0, 1]
/-- A change of velocity along the x axis. Here ε is 1/c², where c is the
    speed of light, and ε = 0 is the case in which it is infinite. -/
noncomputable def B (ε u : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![√(1 + ε * u ^ 2), ε * u, 0, 0, 0; u, √(1 + ε * u ^ 2), 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

theorem S_mul (t x y z t' x' y' z' : ℝ) :
    S t x y z * S t' x' y' z' = S (t + t') (x + x') (y + y') (z + z') := by
  unfold S; entries <;> ring
theorem S_zero : S 0 0 0 0 = 1 := by unfold S; entries
theorem Z_mul (θ φ : ℝ) : Z θ * Z φ = Z (θ + φ) := by
  unfold Z; entries <;> simp only [Real.cos_add, Real.sin_add] <;> ring
theorem Z_zero : Z 0 = 1 := by unfold Z; entries
theorem A_mul (θ φ : ℝ) : A θ * A φ = A (θ + φ) := by
  unfold A; entries <;> simp only [Real.cos_add, Real.sin_add] <;> ring
theorem A_zero : A 0 = 1 := by unfold A; entries
theorem B_zero (ε : ℝ) : B ε 0 = 1 := by unfold B; entries
theorem B_neg {ε : ℝ} (h : 0 ≤ ε) (u : ℝ) : B ε u * B ε (-u) = 1 := by
  have r := Real.mul_self_sqrt (by positivity : 0 ≤ 1 + ε * u ^ 2)
  unfold B; entries
  all_goals first | linear_combination r | ring1

/-- A half-turn about z reverses movement in the plane, rotation about x and velocity along x. -/
theorem Z_S (x y : ℝ) : Z Real.pi * S 0 x y 0 = S 0 (-x) (-y) 0 * Z Real.pi := by unfold Z S; entries
theorem Z_A (θ : ℝ) : Z Real.pi * A θ = A (-θ) * Z Real.pi := by unfold Z A; entries
theorem Z_B (ε u : ℝ) : Z Real.pi * B ε u = B ε (-u) * Z Real.pi := by unfold Z B; entries
/-- A half-turn about x reverses movement along z and rotation about z. -/
theorem A_S (z : ℝ) : A Real.pi * S 0 0 0 z = S 0 0 0 (-z) * A Real.pi := by unfold A S; entries
theorem A_Z (θ : ℝ) : A Real.pi * Z θ = Z (-θ) * A Real.pi := by unfold Z A; entries

/-- Every change of velocity is another one done twice. -/
theorem B_two {ε : ℝ} (h : 0 ≤ ε) (u : ℝ) : ∃ w, B ε w * B ε w = B ε u := by
  obtain ⟨g, hg⟩ : ∃ g, g = √(1 + ε * u ^ 2) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := hg ▸ Real.sqrt_nonneg _
  have gg : g * g = 1 + ε * u ^ 2 := hg ▸ Real.mul_self_sqrt (by positivity)
  obtain ⟨r, r0, rr⟩ : ∃ r, 0 < r ∧ r * r = 2 * (1 + g) :=
    ⟨√(2 * (1 + g)), Real.sqrt_pos.mpr (by positivity), Real.mul_self_sqrt (by positivity)⟩
  have w2 : ε * (u / r) ^ 2 = (g - 1) / 2 := by
    rw [div_pow, pow_two r, rr]; field_simp; linear_combination -gg
  have root : √(1 + ε * (u / r) ^ 2) = r / 2 := by
    rw [w2, show 1 + (g - 1) / 2 = (r / 2) * (r / 2) by linear_combination -rr / 4]
    exact Real.sqrt_mul_self (by positivity)
  refine ⟨u / r, ?_⟩
  unfold B
  rw [root, ← hg]
  have e1 : r / 2 * (r / 2) + ε * (u / r) * (u / r) = g := by linear_combination w2 + rr / 4
  have e2 : r / 2 * (u / r) * 2 = u := by field_simp
  entries
  all_goals first
    | linear_combination e1 | linear_combination ε * e2 | linear_combination e2

/-- **For a moving observer a shift in space is partly a shift in time**,
    by ε. -/
theorem B_S (ε x : ℝ) : B ε 1 * S 0 x 0 0 = S (ε * x) (√(1 + ε) * x) 0 0 * B ε 1 := by
  unfold B S; entries

/-- The moves as invertible matrices. -/
def s (t x y z : ℝ) : Moves := ⟨S t x y z, S (-t) (-x) (-y) (-z), by rw [S_mul]; simp [S_zero],
  by rw [S_mul]; simp [S_zero]⟩
noncomputable def z (θ : ℝ) : Moves := ⟨Z θ, Z (-θ), by rw [Z_mul]; simp [Z_zero], by rw [Z_mul]; simp [Z_zero]⟩
noncomputable def a (θ : ℝ) : Moves := ⟨A θ, A (-θ), by rw [A_mul]; simp [A_zero], by rw [A_mul]; simp [A_zero]⟩
noncomputable def b {ε : ℝ} (h : 0 ≤ ε) (u : ℝ) : Moves :=
  ⟨B ε u, B ε (-u), B_neg h u, by simpa using B_neg h (-u)⟩

/-- The moves that generate all the others. -/
def basic {ε : ℝ} (h : 0 ≤ ε) : Set Moves :=
  range (fun v : ℝ × ℝ × ℝ × ℝ => s v.1 v.2.1 v.2.2.1 v.2.2.2) ∪ range z ∪ range a ∪ range (b h)

/-- **The symmetries of space and time.** For ε > 0 these are the shifts,
    rotations and changes of velocity of special relativity, and for ε = 0
    those of Newton's mechanics. -/
def Sym {ε : ℝ} (h : 0 ≤ ε) : Subgroup Moves := Subgroup.closure (basic h)

variable {ε : ℝ} {h : 0 ≤ ε}

theorem s_mem (t x y w : ℝ) : s t x y w ∈ Sym h :=
  Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨(t, x, y, w), rfl⟩)))
theorem z_mem (θ : ℝ) : z θ ∈ Sym h := Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨θ, rfl⟩)))
theorem a_mem (θ : ℝ) : a θ ∈ Sym h := Subgroup.subset_closure (Or.inl (Or.inr ⟨θ, rfl⟩))
theorem b_mem (u : ℝ) : b h u ∈ Sym h := Subgroup.subset_closure (Or.inr ⟨u, rfl⟩)

variable (h) in
/-- The same moves as members of `Sym`. -/
def gs (t x y w : ℝ) : Sym h := ⟨s t x y w, s_mem t x y w⟩
variable (h) in
noncomputable def gz (θ : ℝ) : Sym h := ⟨z θ, z_mem θ⟩
variable (h) in
noncomputable def ga (θ : ℝ) : Sym h := ⟨a θ, a_mem θ⟩
variable (h) in
noncomputable def gb (u : ℝ) : Sym h := ⟨b h u, b_mem u⟩

/-- A property of the basic moves that products and inverses keep holds for all. -/
theorem all_of {N : Subgroup (Sym h)} (h1 : ∀ t x y w, gs h t x y w ∈ N) (h2 : ∀ θ, gz h θ ∈ N)
    (h3 : ∀ θ, ga h θ ∈ N) (h4 : ∀ u, gb h u ∈ N) (g : Sym h) : g ∈ N := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | one => exact one_mem N
  | mul x y hx hy ih ih' => exact N.mul_mem ih ih'
  | inv x hx ih => exact N.inv_mem ih
  | mem g hg =>
    rcases hg with ((⟨v, rfl⟩ | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) | ⟨u, rfl⟩
    · exact h1 v.1 v.2.1 v.2.2.1 v.2.2.2
    · exact h2 θ
    · exact h3 θ
    · exact h4 u

theorem s_mul (t x y w t' x' y' w' : ℝ) :
    s t x y w * s t' x' y' w' = s (t + t') (x + x') (y + y') (w + w') := Units.ext (S_mul ..)
theorem s_inv (t x y w : ℝ) : (s t x y w)⁻¹ = s (-t) (-x) (-y) (-w) := Units.ext rfl
theorem z_mul (θ φ : ℝ) : z θ * z φ = z (θ + φ) := Units.ext (Z_mul ..)
theorem z_inv (θ : ℝ) : (z θ)⁻¹ = z (-θ) := Units.ext rfl
theorem a_mul (θ φ : ℝ) : a θ * a φ = a (θ + φ) := Units.ext (A_mul ..)
theorem a_inv (θ : ℝ) : (a θ)⁻¹ = a (-θ) := Units.ext rfl
theorem b_inv (u : ℝ) : (b h u)⁻¹ = b h (-u) := Units.ext rfl
theorem z_full : z (2 * Real.pi) = 1 := Units.ext (by
  show Z _ = 1
  unfold Z; entries)
theorem a_full : a (2 * Real.pi) = 1 := Units.ext (by
  show A _ = 1
  unfold A; entries)

/-! ## All of them can be reached without a break -/

theorem matrix_cont {T : Type*} [TopologicalSpace T] {f : T → Matrix (Fin 5) (Fin 5) ℝ}
    (hf : ∀ i j, Continuous fun t => f t i j) : Continuous f := continuous_matrix hf

theorem S_cont : Continuous fun v : ℝ × ℝ × ℝ × ℝ => S v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  refine matrix_cont fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [S] <;> fun_prop
theorem Z_cont : Continuous Z := by
  refine matrix_cont fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Z] <;> fun_prop
theorem A_cont : Continuous A := by
  refine matrix_cont fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
theorem B_cont : Continuous (B ε) := by
  refine matrix_cont fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [B] <;> fun_prop

/-- A family of moves that includes doing nothing stays in one piece with it. -/
theorem in_piece {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (f : T → Moves)
    (hf : ∀ t, f t ∈ Sym h) (c1 : Continuous fun t => (f t).val) (c2 : Continuous fun t => (f t).inv)
    {o : T} (ho : f o = 1) (t : T) : (⟨f t, hf t⟩ : Sym h) ∈ connectedComponent (1 : Sym h) := by
  have c : Continuous f := Units.continuous_iff.mpr ⟨c1, c2⟩
  have c' : Continuous fun t => (⟨f t, hf t⟩ : Sym h) := c.subtype_mk hf
  exact (isPreconnected_range c').subset_connectedComponent ⟨o, Subtype.ext ho⟩ (mem_range_self t)

theorem s_piece (t x y w : ℝ) : gs h t x y w ∈ connectedComponent (1 : Sym h) := by
  have c : Continuous fun v : ℝ × ℝ × ℝ × ℝ => S (-v.1) (-v.2.1) (-v.2.2.1) (-v.2.2.2) :=
    S_cont.comp (f := fun v : ℝ × ℝ × ℝ × ℝ => (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)) (by fun_prop)
  exact in_piece (h := h) (fun v : ℝ × ℝ × ℝ × ℝ => s v.1 v.2.1 v.2.2.1 v.2.2.2)
    (fun v => s_mem v.1 v.2.1 v.2.2.1 v.2.2.2) S_cont c (o := (0, 0, 0, 0)) (Units.ext S_zero) (t, x, y, w)
theorem z_piece (θ : ℝ) : gz h θ ∈ connectedComponent (1 : Sym h) :=
  in_piece (h := h) z z_mem Z_cont (Z_cont.comp continuous_neg) (o := 0) (Units.ext Z_zero) θ
theorem a_piece (θ : ℝ) : ga h θ ∈ connectedComponent (1 : Sym h) :=
  in_piece (h := h) a a_mem A_cont (A_cont.comp continuous_neg) (o := 0) (Units.ext A_zero) θ
theorem b_piece (u : ℝ) : gb h u ∈ connectedComponent (1 : Sym h) :=
  in_piece (h := h) (b h) b_mem B_cont (B_cont.comp continuous_neg) (o := 0) (Units.ext (B_zero ε)) u

theorem connected : PreconnectedSpace (Sym h) := by
  have all := all_of (h := h) (N := Subgroup.connectedComponentOfOne (Sym h)) s_piece z_piece a_piece b_piece
  refine ⟨?_⟩
  have : (Set.univ : Set (Sym h)) = connectedComponent 1 := (Set.eq_univ_of_forall all).symm
  rw [this]; exact isPreconnected_connectedComponent

instance pieces (K : Subgroup (Sym h)) : PreconnectedSpace (Sym h ⧸ K) :=
  have := connected (h := h)
  ⟨by
    rw [← (QuotientGroup.mk_surjective (s := K)).range_eq]
    exact isPreconnected_range QuotientGroup.continuous_mk⟩

/-! ## What a line of readings cannot show -/

variable {K : Subgroup (Sym h)} {M : Sym h ⧸ K → Sym h ⧸ K → Sym h ⧸ K → Prop}

/-- **At any speed of light.** If the readings are in a line, no shift in
    space, rotation or change of velocity changes a reading. -/
theorem unseen (st : Line.Steady (· ≠ ·) M) :
    (∀ x y w, gs h 0 x y w ∈ still (Sym h) (Sym h ⧸ K)) ∧ (∀ θ, gz h θ ∈ still (Sym h) (Sym h ⧸ K)) ∧
    (∀ θ, ga h θ ∈ still (Sym h) (Sym h ⧸ K)) ∧ (∀ u, gb h u ∈ still (Sym h) (Sym h ⧸ K)) := by
  have hz : gz h Real.pi ∈ still (Sym h) (Sym h ⧸ K) := by
    have := half st (g := gz h (Real.pi / 2)) (Subtype.ext (by
      show z _ ^ 4 = 1
      rw [pow_succ, pow_succ, pow_succ, pow_one, z_mul, z_mul, z_mul, ← z_full]; congr 1; ring))
    convert this using 1
    exact Subtype.ext (by show z _ = z _ * z _; rw [z_mul]; congr 1; ring)
  have ha : ga h Real.pi ∈ still (Sym h) (Sym h ⧸ K) := by
    have := half st (g := ga h (Real.pi / 2)) (Subtype.ext (by
      show a _ ^ 4 = 1
      rw [pow_succ, pow_succ, pow_succ, pow_one, a_mul, a_mul, a_mul, ← a_full]; congr 1; ring))
    convert this using 1
    exact Subtype.ext (by show a _ = a _ * a _; rw [a_mul]; congr 1; ring)
  have two : ∀ {k t : Sym h}, k ∈ still (Sym h) (Sym h ⧸ K) → k * t = t⁻¹ * k →
      t * t ∈ still (Sym h) (Sym h ⧸ K) := fun hk e => reversed hk (by rw [e, mul_inv_cancel_right])
  refine ⟨fun x y w => ?_, fun θ => ?_, fun θ => ?_, fun u => ?_⟩
  · have h1 := two (t := gs h 0 (x/2) (y/2) 0) hz (Subtype.ext (by
      show z _ * s _ _ _ _ = (s _ _ _ _)⁻¹ * z _
      rw [s_inv, neg_zero]; exact Units.ext (Z_S _ _)))
    have h2 := two (t := gs h 0 0 0 (w/2)) ha (Subtype.ext (by
      show a _ * s _ _ _ _ = (s _ _ _ _)⁻¹ * a _
      rw [s_inv, neg_zero]; exact Units.ext (A_S _)))
    convert mul_mem h1 h2 using 1
    refine Subtype.ext ?_
    show s _ _ _ _ = (s _ _ _ _ * s _ _ _ _) * (s _ _ _ _ * s _ _ _ _)
    rw [s_mul, s_mul, s_mul]; congr 1 <;> ring
  · have := two (t := gz h (θ/2)) ha (Subtype.ext (Units.ext (A_Z _)))
    convert this using 1
    exact Subtype.ext (by show z _ = z _ * z _; rw [z_mul]; congr 1; ring)
  · have := two (t := ga h (θ/2)) hz (Subtype.ext (Units.ext (Z_A _)))
    convert this using 1
    exact Subtype.ext (by show a _ = a _ * a _; rw [a_mul]; congr 1; ring)
  · obtain ⟨w, hw⟩ := B_two h u
    have := two (t := gb h w) hz (Subtype.ext (Units.ext (Z_B _ _)))
    convert this using 1
    exact Subtype.ext (Units.ext hw.symm)

theorem still_le : still (Sym h) (Sym h ⧸ K) ≤ K := fun g hg => by
  have := mem_still.mp hg ((1 : Sym h) : Sym h ⧸ K)
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at this
  simpa using QuotientGroup.eq.mp this.symm

/-- **At a finite speed of light the readings are all the same.** -/
theorem relativity (pos : 0 < ε) (st : Line.Steady (· ≠ ·) M) : K = ⊤ := by
  obtain ⟨hs, hz, ha, hb⟩ := unseen st
  -- a shift in space for a moving observer, less a shift in space, is a shift in time
  have ht : ∀ t, gs h t 0 0 0 ∈ still (Sym h) (Sym h ⧸ K) := fun t => by
    have h1 := (inferInstance : (still (Sym h) (Sym h ⧸ K)).Normal).conj_mem _ (hs (t/ε) 0 0) (gb h 1)
    have h2 := mul_mem h1 (hs (-(√(1 + ε) * (t/ε))) 0 0)
    convert h2 using 1
    refine Subtype.ext ?_
    show s t 0 0 0 = b h 1 * s 0 (t/ε) 0 0 * (b h 1)⁻¹ * s 0 (-(√(1 + ε) * (t/ε))) 0 0
    have : b h 1 * s 0 (t/ε) 0 0 = s (ε * (t/ε)) (√(1 + ε) * (t/ε)) 0 0 * b h 1 := Units.ext (B_S _ _)
    rw [this, mul_inv_cancel_right, s_mul, mul_div_cancel₀ _ pos.ne', add_neg_cancel]
    simp only [add_zero]
  refine (Subgroup.eq_top_iff' K).mpr fun g => still_le (all_of (fun t x y w => ?_) hz ha hb g)
  convert mul_mem (ht t) (hs x y w) using 1
  refine Subtype.ext ?_
  show s _ _ _ _ = s _ _ _ _ * s _ _ _ _
  rw [s_mul]; simp only [add_zero, zero_add]

#print axioms respects
#print axioms four
#print axioms half
#print axioms reversed
#print axioms B_two
#print axioms B_S
#print axioms connected
#print axioms unseen
#print axioms still_le
#print axioms relativity
end Turn
