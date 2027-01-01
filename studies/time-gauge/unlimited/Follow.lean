import Realm

/- Solutions of the whole constraint. A wave that has not come in stays quiet, the energy of a solution grows at most slowly, and each wave has two
   companions that nearly solve the constraint again. -/
namespace Follow
open Complex Set Fields Budget Hush Realm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section
variable {V : Submodule ℂ (ℝ → E)} {D : Set ℝ} {κ : ℝ → ℝ} {T : ℝ → Op E} {x y : ℝ → E}

/-- What commutes with the energy and does not change takes solutions to solutions. -/
theorem through {A : Op E} (S : Solves V D κ T x y) (m : Moves V D (fun _ => A) (fun _ => 0)) (c : ∀ s ∈ D, Commute (T s) A) : Solves V D κ T (fun s => A (x s)) (fun s => A (y s)) := by
  obtain ⟨x1, x2⟩ := m x S.x_in _ S.first
  obtain ⟨y1, y2⟩ := m y S.y_in _ S.second
  refine ⟨x1, y1, fun s hs => (x2 s hs).congr_deriv ?_, fun s hs => (y2 s hs).congr_deriv ?_⟩
  · simp
  · have e : A (T s (x s)) = T s (A (x s)) := congrArg (fun R : Op E => R (x s)) (c s hs).eq.symm
    simp [e]

theorem nearly (S : Solves V D κ T x y) : Nearly V D κ T x y (fun _ => 0) (fun _ => 0) :=
  ⟨S.x_in, fun s hs => (S.first s hs).congr_deriv (by simp), fun s hs => (S.second s hs).congr_deriv (by simp)⟩
end

/-- From a bound with a weight to a bound for the root. -/
theorem root_le {s μ Φ c : ℝ} (hs : 0 < s) (c0 : 0 ≤ c) (h : s ^ (2 * μ) * Φ ≤ c ^ 2) : Real.sqrt Φ ≤ c * s ^ (-μ) := by
  have p := Real.rpow_pos_of_pos hs μ
  have h2 : s ^ (2 * μ) = (s ^ μ) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; push_cast; ring
  have q := Real.rpow_nonneg hs.le (-μ)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have e : s ^ μ * s ^ (-μ) = 1 := by rw [rj hs (c := 0) (by ring), Real.rpow_zero]
  rw [h2] at h
  calc Φ = (s ^ μ) ^ 2 * Φ * (s ^ (-μ)) ^ 2 := by
        have : (s ^ μ) ^ 2 * (s ^ (-μ)) ^ 2 = 1 := by rw [← mul_pow, e, one_pow]
        linear_combination (-Φ) * this
    _ ≤ c ^ 2 * (s ^ (-μ)) ^ 2 := by gcongr
    _ = _ := by ring

variable {U : World E} {o : ℕ} {x y : ℝ → E}

/-- Between two arrivals the energy of a solution grows at most slowly. -/
theorem slow (h : U.Holds) {n : ℕ} {X Y : ℝ → E} (S : Solves (U.V n) (U.D n) U.κ (U.T n) X Y) {s : ℝ} (hs : s ∈ U.D n) :
    s ^ (-(1 / 6) : ℝ) * energy (U.T n) X Y s ≤ U.S n ^ (-(1 / 6) : ℝ) * energy (U.T n) X Y (U.S n) := by
  have a0 := h.Sp n
  have aD : U.S n ∈ U.D n := ⟨le_rfl, h.mono (Nat.le_succ n)⟩
  have sub : Icc (U.S n) s ⊆ U.D n := Icc_subset_Icc_right hs.2
  have ea := (h.size aD X Y).1
  have w0 : 0 ≤ U.S n ^ (-(1 / 6) : ℝ) * energy (U.T n) X Y (U.S n) := by positivity
  have k := weighted (Φ := energy (U.T n) X Y) (v := fun _ => 0) (f := fun _ => 0) (P := fun _ => 0) (J := 0) (μ := -(1 / 12)) (c := Real.sqrt (U.S n ^ (-(1 / 6) : ℝ) * energy (U.T n) X Y (U.S n))) a0 hs.1
    (fun t ht => (energy_rate (fun t ht => h.symT ht) (h.mT n) (nearly S) (sub ht)).mono sub) (fun t _ => hasDerivWithinAt_const _ _ _) (fun _ _ => le_rfl) le_rfl
    (fun t ht => by
      have := (h.forms (sub ht) (X t)).2
      have hY := sq_nonneg ‖Y t‖
      have tp : 0 < t := a0.trans_le ht.1
      have e : energy (U.T n) X Y t = ‖Y t‖ ^ 2 + U.heat n t (X t) := rfl
      simp only [inner_zero_right, zero_re, mul_zero, add_zero]
      refine this.trans ?_
      rw [e]
      have : 0 ≤ 1 / 6 / t * ‖Y t‖ ^ 2 := by positivity
      calc _ ≤ 1 / 6 / t * U.heat n t (X t) + 1 / 6 / t * ‖Y t‖ ^ 2 := by linarith
        _ = _ := by ring) (fun _ _ => by simp) (fun _ _ => by simp [Real.sqrt_nonneg])
    (by rw [show (2 * -(1 / 12) : ℝ) = -(1 / 6) by norm_num, add_zero, add_zero, Real.sq_sqrt w0])
  rw [show (2 * -(1 / 12) : ℝ) = -(1 / 6) by norm_num, add_zero, add_zero, Real.sq_sqrt w0] at k
  exact k

theorem step (n : ℕ) (s : ℝ) : U.T (n + 1) s = U.T n s + U.K (n + 1) s := by unfold World.T; rw [Finset.sum_range_succ]; abel

/-- A wave that comes in adds no mean energy, because it is quiet. -/
theorem no_heat (h : U.Holds) {i : ℕ} {u v : E} (hu : U.door i u = u) (hv : U.door i v = v) : inner ℂ u (U.K i (U.S i) v) = 0 := by
  have q := h.quiet true i _ le_rfl
  calc _ = inner ℂ (U.door i u) (U.K i (U.S i) (U.door i v)) := by rw [hu, hv]
    _ = inner ℂ u ((U.p true i (U.S i) * U.K i (U.S i) * U.p true i (U.S i)) v) := q.asks.sym _ _
    _ = 0 := by rw [q.none]; simp

theorem at_door (h : U.Holds) (n : ℕ) : U.S (n + 1) ∈ U.D n ∧ U.S (n + 1) ∈ U.D (n + 1) := ⟨⟨h.mono (Nat.le_succ n), le_rfl⟩, ⟨le_rfl, h.mono (Nat.le_succ _)⟩⟩

/-- **A wave that has not come in stays quiet.** -/
theorem still (h : U.Holds) (R : U.Run o x y) {n : ℕ} (l : o ≤ n) : ∀ i, n < i → ∀ s ∈ U.D n, U.door i (x s) = x s ∧ U.door i (y s) = y s := by
  have one : ∀ n, o ≤ n → ∀ i, n < i → U.door i (x (U.S n)) = x (U.S n) ∧ U.door i (y (U.S n)) = y (U.S n) → ∀ s ∈ U.D n, U.door i (x s) = x s ∧ U.door i (y s) = y s := fun n l i ni q s hs => by
    have S := R.solves n l
    have G := through S ((Moves.one).sub (h.md n i ni) |>.congr (B' := fun _ => 0) fun s _ => sub_zero 0) (fun s hs => (Commute.one_right _).sub_right (h.outside ni hs))
    have k := slow h G hs
    have z : energy (U.T n) (fun s => (1 - U.door i) (x s)) (fun s => (1 - U.door i) (y s)) (U.S n) = 0 := by
      simp [energy, LinearMap.sub_apply, q.1, q.2]
    rw [z, mul_zero] at k
    have p := Real.rpow_pos_of_pos (h.pos hs.1) (-(1 / 6) : ℝ)
    obtain ⟨e0, e1, e2, -⟩ := h.size hs (fun s => (1 - U.door i) (x s)) (fun s => (1 - U.door i) (y s))
    have e : energy (U.T n) (fun s => (1 - U.door i) (x s)) (fun s => (1 - U.door i) (y s)) s = 0 := le_antisymm (by by_contra c; push_neg at c; nlinarith) e0
    rw [e, Real.sqrt_zero] at e1 e2
    have zx := norm_le_zero_iff.mp (by simpa using e2)
    have zy := norm_le_zero_iff.mp e1
    simp only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at zx zy
    exact ⟨zx.symm, zy.symm⟩
  induction n, l using Nat.le_induction with
  | base => exact fun i oi => one o le_rfl i oi (R.quiet i oi)
  | succ n l ih => exact fun i ni => one (n + 1) (by omega) i ni (ih i (by omega) _ (at_door h n).1)

/-- The energy of a solution grows at most slowly for ever. No arrival changes it. -/
theorem grows (h : U.Holds) (R : U.Run o x y) {n : ℕ} (l : o ≤ n) : ∀ s ∈ U.D n, s ^ (-(1 / 6) : ℝ) * energy (U.T n) x y s ≤ U.S o ^ (-(1 / 6) : ℝ) * energy (U.T o) x y (U.S o) := by
  induction n, l using Nat.le_induction with
  | base => exact fun s hs => slow h (R.solves o le_rfl) hs
  | succ n l ih =>
    intro s hs
    refine (slow h (R.solves (n + 1) (by omega)) hs).trans ?_
    obtain ⟨d1, d2⟩ := at_door h n
    have q := still h R l (n + 1) (Nat.lt_succ_self n) _ d1
    have e : energy (U.T (n + 1)) x y (U.S (n + 1)) = energy (U.T n) x y (U.S (n + 1)) := by
      unfold energy
      rw [step, LinearMap.add_apply, ← add_assoc, inner_add_right _ _ (U.K (n + 1) (U.S (n + 1)) _), no_heat h q.1 q.1, add_zero]
    rw [e]; exact ih _ d1

theorem size_le (h : U.Holds) (R : U.Run o x y) : ∃ N, 0 ≤ N ∧ ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ N * s ^ (1 / 12 : ℝ) := by
  have aD : U.S o ∈ U.D o := ⟨le_rfl, h.mono (Nat.le_succ o)⟩
  have w0 : 0 ≤ U.S o ^ (-(1 / 6) : ℝ) * energy (U.T o) x y (U.S o) := mul_nonneg (Real.rpow_nonneg (h.Sp o).le _) (h.size aD x y).1
  refine ⟨2 * Real.sqrt (U.S o ^ (-(1 / 6) : ℝ) * energy (U.T o) x y (U.S o)), by positivity, fun n l s hs => ?_⟩
  have g := grows h R l s hs
  have r := root_le (μ := -(1 / 12)) (Φ := energy (U.T n) x y s) (h.pos hs.1) (Real.sqrt_nonneg _) (by rw [show (2 * -(1 / 12) : ℝ) = -(1 / 6) by norm_num, Real.sq_sqrt w0]; exact g)
  rw [neg_neg] at r
  have := (h.size hs x y).2.2.2
  linarith

/-- The energy of the matter takes solutions to solutions. So it needs no upper limit either. -/
theorem matter (h : U.Holds) (R : U.Run o x y) : U.Run o (fun s => U.H (x s)) (fun s => U.H (y s)) :=
  ⟨fun n l => through (R.solves n l) (h.mH n) fun s hs => (Commute.sum_left _ _ _ fun j hj => (h.HK j s (h.into (by have := Finset.mem_range.mp hj; omega) hs)).symm).add_left ((Commute.refl _).smul_left _),
    fun i oi => by
      have c : ∀ u, U.door i (U.H u) = U.H (U.door i u) := fun u => congrArg (fun R : Op E => R u) (h.Hp true i _ le_rfl).eq.symm
      rw [c, c, (R.quiet i oi).1, (R.quiet i oi).2]; exact ⟨rfl, rfl⟩⟩

/-- The two operators of wave i. -/
noncomputable def ls (U : World E) (i : ℕ) (s : ℝ) : Op E := Hush.el (U.p true i s) (U.p false i s)
noncomputable def ms (U : World E) (i : ℕ) (s : ℝ) : Op E := Hush.em (U.p true i s) (U.p false i s)

theorem carried (h : U.Holds) {n i : ℕ} (l : i ≤ n) : Moves (U.V n) (U.D n) (ls U i) (fun s => (U.κ s / 2 : ℂ) • (U.T n s * ms U i s - ms U i s * U.T n s)) ∧
    Moves (U.V n) (U.D n) (ms U i) (fun s => -(U.κ s / 2 : ℂ) • (U.T n s * ls U i s - ls U i s * U.T n s)) := by
  have g : ∀ σ, ∀ s ∈ U.D n, U.T n s * U.p σ i s - U.p σ i s * U.T n s = U.K i s * U.p σ i s - U.p σ i s * U.K i s := fun σ s hs => by
    have c := ((h.others l hs).2.2.1 σ).eq
    have e : U.T n s * U.p σ i s - U.p σ i s * U.T n s = U.K i s * U.p σ i s - U.p σ i s * U.K i s + ((U.T n s - U.K i s) * U.p σ i s - U.p σ i s * (U.T n s - U.K i s)) := by noncomm_ring
    rw [e, c]; abel
  have e : (I * I : ℂ) = -1 := I_mul_I
  constructor
  · refine (((Moves.one).sub ((h.mp true n i l).smul (1 / 2))).sub ((h.mp false n i l).smul (1 / 2))).congr fun s hs => ?_
    have h1 := g true s hs
    have h2 := g false s hs
    have h3 : U.T n s * ms U i s - ms U i s * U.T n s = (I / 2 : ℂ) • (U.T n s * U.p true i s - U.p true i s * U.T n s) - (I / 2 : ℂ) • (U.T n s * U.p false i s - U.p false i s * U.T n s) := by
      unfold ms Hush.em; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [h3, h1, h2]
    simp only [World.sg, if_true, Bool.false_eq_true, if_false]
    module
  · refine (((h.mp true n i l).smul (I / 2)).sub ((h.mp false n i l).smul (I / 2))).congr fun s hs => ?_
    have h1 := g true s hs
    have h2 := g false s hs
    have h3 : U.T n s * ls U i s - ls U i s * U.T n s = -((1 / 2 : ℂ) • (U.T n s * U.p true i s - U.p true i s * U.T n s)) - (1 / 2 : ℂ) • (U.T n s * U.p false i s - U.p false i s * U.T n s) := by
      unfold ls Hush.el; simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [h3, h1, h2]
    simp only [World.sg, if_true, Bool.false_eq_true, if_false, smul_sub, smul_smul, smul_neg]
    have a1 : (I / 2 * (-1 * I * (U.κ s / 2)) : ℂ) = U.κ s / 4 := by linear_combination (-(U.κ s : ℂ) / 4) * e
    have a2 : (I / 2 * (-(-1) * I * (U.κ s / 2)) : ℂ) = -(U.κ s / 4) := by linear_combination ((U.κ s : ℂ) / 4) * e
    rw [a1, a2]; module

/-- **The two companions of wave i** nearly solve the constraint, and the same holds after its energy has acted on them. -/
theorem pair (h : U.Holds) (R : U.Run o x y) {n i : ℕ} (l : o ≤ n) (il : i ≤ n) :
    Nearly (U.V n) (U.D n) U.κ (U.T n) (X (ls U i) (ms U i) x y) (Y (U.T n) (ls U i) (ms U i) x y) (fun _ => 0) (gap U.κ (U.T n) (U.T' n) (ls U i) (ms U i) x y) ∧
      Nearly (U.V n) (U.D n) U.κ (U.T n) (fun s => U.W i s (X (ls U i) (ms U i) x y s)) (fun s => U.W i s (Y (U.T n) (ls U i) (ms U i) x y s)) (fun s => U.W' i s (X (ls U i) (ms U i) x y s))
        (fun s => U.W i s (gap U.κ (U.T n) (U.T' n) (ls U i) (ms U i) x y s) + U.W' i s (Y (U.T n) (ls U i) (ms U i) x y s)) := by
  obtain ⟨ml, mm⟩ := carried h il
  obtain ⟨x1, y1, x2, y2⟩ := companions (R.solves n l) (h.mT n) ml mm
  obtain ⟨a1, a2⟩ := h.mW n i il _ x1 _ x2
  obtain ⟨-, b2⟩ := h.mW n i il _ y1 _ y2
  refine ⟨⟨x1, fun s hs => (x2 s hs).congr_deriv (add_zero _).symm, y2⟩, ⟨a1, fun s hs => (a2 s hs).congr_deriv ?_, fun s hs => (b2 s hs).congr_deriv ?_⟩⟩
  · simp only [map_smul]; abel
  · have c : ∀ u, U.W i s (U.T n s u) = U.T n s (U.W i s u) := fun u => by
      have c1 := (h.others il hs).2.1.add_left (h.own i s (h.into il hs))
      rw [sub_add_cancel] at c1
      exact congrArg (fun R : Op E => R u) c1.eq.symm
    simp only [map_add, map_neg, map_smul, c]; abel

#print axioms still
#print axioms grows
#print axioms matter
#print axioms carried
#print axioms pair
end Follow
