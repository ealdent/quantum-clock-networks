import Chance
import Awhile
import Stretched
import Tunes
import Mathlib.LinearAlgebra.Matrix.Polynomial

/- How long do questions tell time in a universe in which every state comes back? Two levels of the energy are enough to see that a question does not come back for a while. Almost all questions tell time as long as no moment is reached at which the whole universe is again what it was. -/
namespace HowLong
open Typical Untold Bare Beats Filter Boundless Chance Awhile Returns Solved Generate Matrix MeasureTheory
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- The state `x` has the energy `l`. -/
def Level (V : ℝ → J →ₗᵢ[ℂ] J) (l : ℝ) (x : J) : Prop := ∀ t, V t x = Kasner.phase (t * l) • x

/-- After the time `t` the whole universe is again what it was: all that has happened to every state is the same factor, which cannot be seen. -/
def Whole (V : ℝ → J →ₗᵢ[ℂ] J) (t : ℝ) : Prop := ∃ z : ℂ, ∀ x, V t x = z • x

/-- **The readings of the question tell the time in every interval shorter than `T`.** Somebody is given the readings in such an interval, without order and without numbers. The time `t` fits the differences between them, and every other time that fits them is `t` up to the zero point, the unit and the direction. -/
def Reads (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (c : Fin k → D) (T : ℝ) : Prop :=
  ∀ (R : Type) (t : R → ℝ) (a b : ℝ), Function.Injective t → a ≤ b → b - a < T → Set.range t = Set.Icc a b →
    (∃ κ, Pace.Part (fun x y => ‖asked V ι c (t x) - asked V ι c (t y)‖) κ t) ∧ ∀ (κ : ℝ) (t' : R → ℝ), Pace.Part (fun x y => ‖asked V ι c (t x) - asked V ι c (t y)‖) κ t' → ∃ z s : ℝ, s ≠ 0 ∧ ∀ r, t' r = z + s * t r

section matrices

/-- What the question shows of `n + 1` given states, without the state `p`. -/
noncomputable def minor {n : ℕ} (e : Fin (n + 1) → J) (ι : D →ₗᵢ[ℂ] J) (c : Fin n → D) (p : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => ⟪e (p.succAbove a), ι (c b)⟫_ℂ

/-- Independent states can be given any products with a state of the domain. -/
theorem any (dense : DenseRange ι) {n : ℕ} {e : Fin n → J} (free : LinearIndependent ℂ e) (v : Fin n → ℂ) : ∃ y : D, ∀ m, ⟪e m, ι y⟫_ℂ = v m := by
  let L : D →ₗ[ℂ] Fin n → ℂ := LinearMap.pi fun m => (innerₛₗ ℂ (e m)).comp ι.toLinearMap
  suffices h : LinearMap.range L = ⊤ by
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp h v
    exact ⟨y, fun m => congrFun hy m⟩
  by_contra h
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let d : Fin n → ℂ := fun m => f (Pi.single m 1)
  have ex : ∀ v : Fin n → ℂ, f v = ∑ m, d m * v m := fun v => by
    have := LinearMap.pi_apply_eq_sum_univ f v
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext i; rw [Pi.single_apply]; simp only [eq_comm]
  have z : ∑ m, starRingEnd ℂ (d m) • e m = 0 := by
    refine inner_self_eq_zero (𝕜 := ℂ) |>.mp (dense.induction_on (p := fun y => ⟪∑ m, starRingEnd ℂ (d m) • e m, y⟫_ℂ = 0) _ (isClosed_eq (by fun_prop) continuous_const) fun y => ?_)
    have := hf ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ex] at this
    beta_reduce
    rw [sum_inner, ← this]
    exact Finset.sum_congr rfl fun m _ => by rw [inner_smul_left, Complex.conj_conj]; rfl
  have c := Fintype.linearIndependent_iff.mp free _ z
  refine f0 (LinearMap.ext fun v => ?_)
  rw [ex, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun m _ => by rw [(map_eq_zero _).mp (c m), zero_mul]

/-- Almost all questions show enough of the given states. -/
theorem shows (dense : DenseRange ι) {n : ℕ} {e : Fin (n + 1) → J} (free : LinearIndependent ℂ e) (p : Fin (n + 1)) : Firm fun c : Fin n → D => (minor e ι c p).det ≠ 0 := by
  refine ⟨?_, fun d hd c => ?_⟩
  · choose y hy using fun b : Fin n => any dense free (Pi.single (p.succAbove b) 1)
    refine ⟨y, ?_⟩
    have : minor e ι y p = 1 := by
      ext a b
      show ⟪e (p.succAbove a), ι (y b)⟫_ℂ = _
      rw [hy, Matrix.one_apply, Pi.single_apply]
      simp only [Fin.succAbove_right_inj]
    show (minor e ι y p).det ≠ 0
    rw [this, det_one]; exact one_ne_zero
  · let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun a b => Polynomial.C (minor e ι d p a b) + Polynomial.X * Polynomial.C (minor e ι c p a b)
    have ev : ∀ δ : ℝ, M.det.eval (δ : ℂ) = (minor e ι (d + (δ : ℂ) • c) p).det := fun δ => by
      show Polynomial.evalRingHom (δ : ℂ) M.det = _
      rw [RingHom.map_det]
      congr 1
      ext a b
      show Polynomial.eval (δ : ℂ) (Polynomial.C (minor e ι d p a b) + Polynomial.X * Polynomial.C (minor e ι c p a b)) = ⟪e (p.succAbove a), ι (d b + (δ : ℂ) • c b)⟫_ℂ
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, map_add, map_smul, inner_add_right, inner_smul_right]
      rfl
    have q0 : M.det ≠ 0 := fun h => hd (by
      have := ev 0
      rw [h, Polynomial.eval_zero, Complex.ofReal_zero, zero_smul, add_zero] at this
      exact this.symm)
    refine (((M.det.roots.toFinset.finite_toSet).preimage (Complex.ofReal_injective.injOn)).subset fun δ hδ => ?_).countable
    simp only [Set.mem_setOf_eq, not_not] at hδ
    simpa [q0] using (ev δ).trans hδ

end matrices

variable (w : World V ι U H ψ)

include w in
/-- If the question comes back after the time `x`, the motion only mixes its "yes" states. -/
theorem mixes {c : Fin k → D} {x : ℝ} (back : asked V ι c x = asked V ι c 0) : ∃ B : Matrix (Fin k) (Fin k) ℂ, ∀ i, V x (ι (c i)) = ∑ j, B j i • ι (c j) := by
  let K := LinearMap.range (put ι c).toLinearMap
  have own : ∀ i, ι (c i) ∈ K := fun i => ⟨⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  have le : K ≤ Submodule.span ℂ (Set.range fun j => ι (c j)) := by
    rintro _ ⟨u, rfl⟩
    have e : (Yes c).map ι.toLinearMap = Submodule.span ℂ (Set.range fun j => ι (c j)) := by
      rw [show Yes c = Submodule.span ℂ (Set.range c) from rfl, Submodule.map_span, ← Set.range_comp]; rfl
    exact e ▸ (Submodule.mem_map_of_mem u.2 : ι u.1 ∈ (Yes c).map ι.toLinearMap)
  have mem : ∀ i, V x (ι (c i)) ∈ K := fun i => by
    have yes : asked V ι c x (V x (ι (c i))) = V x (ι (c i)) := by
      show V x (K.starProjection (V (-x) (V x (ι (c i))))) = _
      rw [← w.add, neg_add_cancel, w.none, Submodule.starProjection_eq_self_iff.mpr (own i)]
    have zero : asked V ι c 0 (V x (ι (c i))) = K.starProjection (V x (ι (c i))) := by
      show V 0 (K.starProjection (V (-0) _)) = _
      rw [neg_zero, w.none, w.none]
    rw [back, zero] at yes
    exact Submodule.starProjection_eq_self_iff.mp yes
  choose B hB using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (le (mem i))
  exact ⟨Matrix.of fun j i => B i j, fun i => (hB i).symm⟩

/-- What a state with a sharp energy sees of the motion. -/
theorem seen {l : ℝ} {e : J} (h : Level V l e) (x : ℝ) (y : J) : ⟪e, V x y⟫_ℂ = Kasner.phase (x * l) * ⟪e, y⟫_ℂ := by
  have : ⟪e, y⟫_ℂ = starRingEnd ℂ (Kasner.phase (x * l)) * ⟪e, V x y⟫_ℂ := by rw [← inner_smul_left, ← h, (V x).inner_map_map]
  rw [this, ← mul_assoc, mul_comm (Kasner.phase _), Kasner.phase_conj, one_mul]

include w in
/-- **Two levels are enough.** Let the question show enough of `n + 1` states with sharp energies. If it comes back after the time `x`, two of these states have the same phase then. -/
theorem same {n : ℕ} {e : Fin (n + 1) → J} {l : Fin (n + 1) → ℝ} (h : ∀ m, Level V (l m) (e m)) {c : Fin n → D} {p q : Fin (n + 1)} (hp : (minor e ι c p).det ≠ 0) (hq : (minor e ι c q).det ≠ 0) {x : ℝ} (back : asked V ι c x = asked V ι c 0) :
    Kasner.phase (x * l p) = Kasner.phase (x * l q) := by
  obtain ⟨B, hB⟩ := mixes w back
  have ph : ∀ a : ℝ, Kasner.phase a ≠ 0 := fun a z => by have := Kasner.phase_norm a; rw [z, norm_zero] at this; exact zero_ne_one this
  have key : ∀ r : Fin (n + 1), (minor e ι c r).det ≠ 0 → ∏ a, Kasner.phase (x * l (r.succAbove a)) = B.det := fun r hr => by
    have m : Matrix.diagonal (fun a => Kasner.phase (x * l (r.succAbove a))) * minor e ι c r = minor e ι c r * B := by
      ext a b
      rw [Matrix.diagonal_mul, Matrix.mul_apply]
      show Kasner.phase (x * l (r.succAbove a)) * ⟪e (r.succAbove a), ι (c b)⟫_ℂ = ∑ j, ⟪e (r.succAbove a), ι (c j)⟫_ℂ * B j b
      rw [← seen (h _), hB, inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]
    have := congrArg Matrix.det m
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at this
    exact mul_left_cancel₀ hr this
  have all : ∀ r : Fin (n + 1), ∏ m, Kasner.phase (x * l m) = Kasner.phase (x * l r) * ∏ a, Kasner.phase (x * l (r.succAbove a)) := fun r => Fin.prod_univ_succAbove _ r
  have a := all p
  rw [all q, key p hp, key q hq] at a
  have b0 : B.det ≠ 0 := by rw [← key p hp]; exact Finset.prod_ne_zero_iff.mpr fun a _ => ph _
  exact (mul_right_cancel₀ b0 a).symm

theorem phase_eq {a b : ℝ} (h : Kasner.phase a = Kasner.phase b) : ∃ m : ℤ, a - b = 2 * Real.pi * m := by
  unfold Kasner.phase at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨-m, ?_⟩
  have := congrArg Complex.im hm
  simp at this
  push_cast; linarith

/-- States with sharp energies whose phases differ are independent. -/
theorem pair {x l l' : ℝ} {a b : J} (ha : Level V l a) (hb : Level V l' b) (a0 : a ≠ 0) (b0 : b ≠ 0) (ne : Kasner.phase (x * l) ≠ Kasner.phase (x * l')) {s t : ℂ} (h : s • a + t • b = 0) : s = 0 ∧ t = 0 := by
  have q := congrArg (V x) h
  rw [map_add, map_smul, map_smul, ha, hb, map_zero] at q
  have s0 : s = 0 := by
    have : (s * (Kasner.phase (x * l) - Kasner.phase (x * l'))) • a = 0 := by
      have e : t • b = -(s • a) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, h]
      rw [smul_comm t, e] at q
      rw [← q]; module
    exact (mul_eq_zero.mp ((smul_eq_zero.mp this).resolve_right a0)).resolve_right (sub_ne_zero.mpr ne)
  rw [s0, zero_smul, zero_add] at h
  exact ⟨s0, (smul_eq_zero.mp h).resolve_right b0⟩

/-- Two such states can be completed by further ones, when the states with sharp energies make up the universe and there are enough states. -/
theorem complete (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) {n : ℕ} (room : ∃ v : Fin (n + 2) → J, LinearIndependent ℂ v) {x l l' : ℝ} {a b : J} (ha : Level V l a) (hb : Level V l' b) (a0 : a ≠ 0) (b0 : b ≠ 0) (ne : Kasner.phase (x * l) ≠ Kasner.phase (x * l')) :
    ∃ (e : Fin (n + 2) → J) (m : Fin (n + 2) → ℝ) (p q : Fin (n + 2)), LinearIndependent ℂ e ∧ (∀ i, Level V (m i) (e i)) ∧ e p = a ∧ e q = b := by
  classical
  have ab : a ≠ b := fun h => by
    have := (pair ha hb a0 b0 ne (s := 1) (t := -1) (by rw [h]; module)).1
    exact one_ne_zero this
  have two : LinearIndepOn ℂ id ({a, b} : Set J) := by
    rw [LinearIndepOn.pair_iff _ ab]
    exact fun s t h => pair ha hb a0 b0 ne h
  obtain ⟨B, sub, le, sp, ind⟩ := exists_linearIndepOn_id_extension two (t := {x | Sharp V x}) (by rintro _ (rfl | rfl); exacts [⟨l, ha⟩, ⟨l', hb⟩])
  have many : ((n + 2 : ℕ) : ℕ∞) ≤ B.encard := by
    by_contra few
    push_neg at few
    have fin : B.Finite := Set.finite_of_encard_le_coe few.le
    haveI := fin.fintype
    have cl : (Submodule.span ℂ B : Set J) = Set.univ := by
      have c : IsClosed (Submodule.span ℂ B : Set J) := by
        haveI := FiniteDimensional.span_of_finite ℂ fin
        exact Submodule.closed_of_finiteDimensional _
      have d : Dense (Submodule.span ℂ B : Set J) := full.mono (Submodule.span_le.mpr sp)
      rw [← c.closure_eq, d.closure_eq]
    obtain ⟨v, hv⟩ := room
    have c := linearIndependent_le_span' v hv B (by rw [cl]; exact Set.subset_univ _)
    rw [Cardinal.mk_fin, Nat.cast_le] at c
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at few
    exact absurd c (not_le.mpr (by exact_mod_cast few))
  obtain ⟨F, abF, FB, card⟩ := Set.exists_superset_subset_encard_eq le ((Set.encard_pair ab).le.trans (by exact_mod_cast Nat.le_add_left 2 n)) many
  have fF : F.Finite := Set.finite_of_encard_eq_coe card
  haveI := fF.fintype
  have cF : Fintype.card F = n + 2 := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at card
    exact_mod_cast card
  let E := (Fintype.equivFinOfCardEq cF).symm
  choose m hm using fun i => sub (FB (E i).2)
  refine ⟨fun i => (E i : J), m, E.symm ⟨a, abF (Set.mem_insert _ _)⟩, E.symm ⟨b, abF (Set.mem_insert_of_mem _ rfl)⟩, ?_, hm, by simp, by simp⟩
  have := (ind.mono FB : LinearIndepOn ℂ id F)
  exact LinearIndependent.comp this E E.injective

/-- If the universe is not again what it was after the time `x`, two states with sharp energies have different phases then. -/
theorem differ (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) {x : ℝ} (no : ¬Whole V x) : ∃ (l l' : ℝ) (a b : J), Level V l a ∧ Level V l' b ∧ a ≠ 0 ∧ b ≠ 0 ∧ Kasner.phase (x * l) ≠ Kasner.phase (x * l') := by
  by_contra h
  push_neg at h
  refine no ?_
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ∀ y, Sharp V y → V x y = z • y := by
    by_cases e : ∃ (l : ℝ) (a : J), Level V l a ∧ a ≠ 0
    · obtain ⟨l, a, ha, a0⟩ := e
      refine ⟨Kasner.phase (x * l), fun y ⟨l', hy⟩ => ?_⟩
      rcases eq_or_ne y 0 with rfl | y0
      · rw [map_zero, smul_zero]
      · rw [h l l' a y ha hy a0 y0]; exact hy x
    · push_neg at e
      exact ⟨0, fun y ⟨l', hy⟩ => by rw [e l' y hy, map_zero, smul_zero]⟩
  refine ⟨z, fun y => closure_minimal (s := (Submodule.span ℂ {x | Sharp V x} : Set J)) (t := {y | V x y = z • y}) (fun y hy => ?_) (isClosed_eq (V x).continuous (by fun_prop)) (full y)⟩
  show V x y = z • y
  induction hy using Submodule.span_induction with
  | mem y h => exact hz y h
  | zero => rw [map_zero, smul_zero]
  | add y y' _ _ a b => rw [map_add, a, b, smul_add]
  | smul s y _ a => rw [map_smul, a, smul_comm]

include w in
theorem negate {c : Fin k → D} {x : ℝ} (h : asked V ι c x = asked V ι c 0) : asked V ι c (-x) = asked V ι c 0 := by
  have := moved w c 0 x
  rwa [h, sub_self, norm_zero, zero_sub, eq_comm, norm_eq_zero, sub_eq_zero] at this

include w in
/-- **Almost no question comes back before the universe does.** -/
theorem lasts (dense : DenseRange ι) (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) {n : ℕ} (room : ∃ v : Fin (n + 2) → J, LinearIndependent ℂ v) {T : ℝ} (T0 : 0 < T) (no : ∀ x, 0 < x → x < T → ¬Whole V x) :
    ∃ P : (Fin (n + 1) → D) → Prop, Firm P ∧ ∀ c, P c → ∀ x, |x| < T → asked V ι c x = asked V ι c 0 → x = 0 := by
  -- One time at which the universe is not what it was.
  have one : ∀ x, ¬Whole V x → ∃ (P : (Fin (n + 1) → D) → Prop) (l l' : ℝ), Firm P ∧ Kasner.phase (x * l) ≠ Kasner.phase (x * l') ∧ ∀ c, P c → ∀ y, asked V ι c y = asked V ι c 0 → Kasner.phase (y * l) = Kasner.phase (y * l') := fun x hx => by
    obtain ⟨l, l', a, b, ha, hb, a0, b0, ne⟩ := differ full hx
    obtain ⟨e, m, p, q, free, he, rfl, rfl⟩ := complete full room ha hb a0 b0 ne
    refine ⟨fun c => (minor e ι c p).det ≠ 0 ∧ (minor e ι c q).det ≠ 0, m p, m q, (shows dense free p).and (shows dense free q), fun h => ne ?_, fun c hc y back => same w he hc.1 hc.2 back⟩
    have own : ∀ {s s' : ℝ} {y : J}, y ≠ 0 → Level V s y → Level V s' y → ∀ x, Kasner.phase (x * s) = Kasner.phase (x * s') := fun y0 h h' x => smul_left_injective ℂ y0 ((h x).symm.trans (h' x))
    rw [own a0 ha (he p), own b0 hb (he q), h]
  obtain ⟨P, l, l', hP, ne, low⟩ := one (T / 2) (no _ (half_pos T0) (half_lt_self T0))
  have ll : l - l' ≠ 0 := fun h => ne (by rw [sub_eq_zero.mp h])
  -- So there are only finitely many times at which it could come back.
  let N : Set ℝ := {x | (0 < x ∧ x < T) ∧ Kasner.phase (x * l) = Kasner.phase (x * l')}
  have fN : N.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (T * |l - l'| / (2 * Real.pi))
    refine ((Set.finite_Icc (-(M : ℤ)) M).image fun m : ℤ => 2 * Real.pi * m / (l - l')).subset fun x hx => ?_
    obtain ⟨m, hm⟩ := phase_eq hx.2
    have e : x * (l - l') = 2 * Real.pi * m := by linarith
    refine ⟨m, ?_, by show 2 * Real.pi * m / (l - l') = x; rw [← e, mul_div_cancel_right₀ _ ll]⟩
    have a : 2 * Real.pi * |(m : ℝ)| < T * |l - l'| := by
      have := congrArg abs e
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hx.1.1] at this
      rw [← this]
      exact mul_lt_mul_of_pos_right hx.1.2 (abs_pos.mpr ll)
    have b : |(m : ℝ)| < M := by
      refine lt_trans ?_ hM
      rw [lt_div_iff₀ (by positivity)]; linarith
    have c : |m| < (M : ℤ) := by exact_mod_cast b
    exact ⟨(abs_lt.mp c).1.le, (abs_lt.mp c).2.le⟩
  haveI := fN.fintype
  choose Q s s' hQ neQ lowQ using fun x : N => one x (no x x.2.1.1 x.2.1.2)
  refine ⟨fun c => P c ∧ ∀ x, Q x c, hP.and (Firm.all hQ), fun c hc x hx back => ?_⟩
  -- Only positive times have to be looked at.
  have pos : ∀ x, 0 < x → x < T → asked V ι c x ≠ asked V ι c 0 := fun x x0 xT back => by
    let y : N := ⟨x, ⟨x0, xT⟩, low c hc.1 x back⟩
    exact neQ y (lowQ y c (hc.2 y) x back)
  rcases lt_trichotomy x 0 with h | h | h
  · exact absurd (negate w back) (pos (-x) (by linarith) (by rwa [abs_of_neg h] at hx))
  · exact h
  · exact absurd back (pos x h (by rwa [abs_of_pos h] at hx))

include w in
theorem reads_of {c : Fin k → D} {T : ℝ} (T0 : 0 < T) (h : ∀ x, |x| < T → asked V ι c x = asked V ι c 0 → x = 0) : Reads V ι c T := fun R t a b it ab short fill => by
  refine awhile w (T := max (b - a) (T / 2)) (lt_max_of_lt_right (half_pos T0)) (fun x hx => h x (hx.trans_lt (max_lt short (half_lt_self T0)))) it ab (le_max_left _ _) fill

include w in
/-- **When the universe is again what it was, so is every question.** -/
theorem again {T : ℝ} (h : Whole V T) (c : Fin k → D) (t : ℝ) : asked V ι c (t + T) = asked V ι c t := by
  obtain ⟨z, hz⟩ := h
  ext y
  show V (t + T) ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-(t + T)) y)) = V t ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-t) y))
  rw [neg_add_rev, w.add (-T), w.add t T, hz, ← map_smul, ← hz, ← w.add, add_neg_cancel, w.none]

include w in
/-- **Then no time fits longer.** Take the readings of any question in an interval that is as long as `T`, or longer. No time at all fits the differences between them. -/
theorem stops {T : ℝ} (T0 : 0 < T) (h : Whole V T) (c : Fin k → D) {R : Type*} {t : R → ℝ} {a : ℝ} (fill : ∀ x, a ≤ x → x ≤ a + T → ∃ r, t r = x) (κ : ℝ) (t' : R → ℝ) : ¬Pace.Part (fun x y => ‖asked V ι c (t x) - asked V ι c (t y)‖) κ t' := fun p => by
  obtain ⟨r, hr⟩ := fill a le_rfl (by linarith)
  obtain ⟨s, hs⟩ := fill (a + T) (by linarith) le_rfl
  have same : t' s = t' r := by
    refine eq_of_forall_dist_le fun ε e => ?_
    obtain ⟨δ, d, f⟩ := p.small ε e
    refine (f s r ?_).le
    rwa [hr, hs, again w h, sub_self, norm_zero]
  have := congrArg t (p.inj same)
  rw [hr, hs] at this; linarith

theorem empty_sure {X : Type*} [AddCommGroup X] [Module ℂ X] : ¬Sure (∅ : Set X) := fun ⟨_, h⟩ => Set.not_countable_univ ((h 0).mono fun _ _ => Set.notMem_empty _)

include w in
/-- **How long do the questions tell time?** Let the states with a sharp energy make up the universe, so that every state comes back. Take questions with a finite number of "yes" states that is smaller than the number of all states. Almost all of them tell the time in every interval shorter than `T`, if and only if the universe is not again what it was after any time shorter than `T`. -/
theorem exactly (dense : DenseRange ι) (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) {n : ℕ} (room : ∃ v : Fin (n + 2) → J, LinearIndependent ℂ v) {T : ℝ} (T0 : 0 < T) :
    Sure {c : Fin (n + 1) → D | Reads V ι c T} ↔ ∀ x, 0 < x → x < T → ¬Whole V x := by
  refine ⟨fun h x x0 xT whole => empty_sure (h.mono fun c hc => ?_), fun no => ?_⟩
  · obtain ⟨⟨κ, p⟩, -⟩ := hc (Set.Icc (0 : ℝ) x) Subtype.val 0 x Subtype.val_injective x0.le (by linarith) Subtype.range_coe
    exact stops w x0 whole c (a := 0) (fun y y0 yx => ⟨⟨y, y0, by linarith⟩, rfl⟩) κ _ p
  · obtain ⟨P, hP, h⟩ := lasts w dense full room T0 no
    refine (hP.sure (Q := fun c => ∀ x, |x| < T → asked V ι c x = asked V ι c 0 → x = 0) h fun c z z0 q x hx back => ?_).mono fun c hc => reads_of w T0 hc
    rw [asked_scale c z0] at back
    exact q x hx back

section motion
variable [CompleteSpace J]
open Stretched

/-- **A universe that is again what it was after some time is made of states with sharp energies.** -/
theorem rounds (m : Motion V) {T : ℝ} (T0 : 0 < T) (h : Whole V T) : Dense (Submodule.span ℂ {x | Sharp V x} : Set J) := by
  haveI : Fact (0 < T) := ⟨T0⟩
  obtain ⟨z, hz⟩ := h
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  by_contra y0
  have z1 : ‖z‖ = 1 := by
    have := (V T).norm_map y
    rw [hz, norm_smul] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr y0) (this.trans (one_mul _).symm)
  -- The energies that fit.
  let l : ℤ → ℝ := fun n => -(Complex.arg z + 2 * Real.pi * n) / T
  have lz : ∀ n, Kasner.phase (T * l n) = z := fun n => by
    unfold Kasner.phase
    have e : -Complex.I * ((T * l n : ℝ) : ℂ) = Complex.arg z * Complex.I + n * (2 * Real.pi * Complex.I) := by
      have : T * l n = -(Complex.arg z + 2 * Real.pi * n) := by show T * (_ / T) = _; rw [mul_div_cancel₀ _ T0.ne']
      rw [this]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [z1, Complex.ofReal_one, one_mul] at this
  have conj' : ∀ a : ℝ, Kasner.phase (-a) * Kasner.phase a = 1 := fun a => by rw [← Kasner.phase_add, neg_add_cancel, Kasner.phase_zero]
  let g : ℤ → ℝ → J := fun n s => Kasner.phase (-(s * l n)) • V s y
  have cg : ∀ n, Continuous (g n) := fun n => (Kasner.phase_cont.comp (by fun_prop)).smul (m.cont y)
  have pg : ∀ n s, g n (s + T) = g n s := fun n s => by
    show Kasner.phase (-((s + T) * l n)) • V (s + T) y = Kasner.phase (-(s * l n)) • V s y
    rw [m.add, hz, map_smul, smul_smul, add_mul, neg_add, Kasner.phase_add, mul_assoc]
    congr 1
    conv_lhs => rw [← lz n]
    rw [conj', mul_one]
  -- The part of the state with the energy `l n`.
  let P : ℤ → J := fun n => ∫ s in (0 : ℝ)..T, g n s
  have turn : ∀ n (t : ℝ), ∫ s in t..t + T, g n s = P n := fun n t => by
    have d : ∀ t : ℝ, HasDerivAt (fun t => ∫ s in t..t + T, g n s) 0 t := fun t => by
      have ii : ∀ a b, IntervalIntegrable (g n) volume a b := fun a b => (cg n).intervalIntegrable _ _
      have a := intervalIntegral.integral_hasDerivAt_right (ii 0 (t + T)) ((cg n).stronglyMeasurableAtFilter _ _) (cg n).continuousAt
      have a' := a.scomp t ((hasDerivAt_id t).add_const T)
      have b := intervalIntegral.integral_hasDerivAt_right (ii 0 t) ((cg n).stronglyMeasurableAtFilter _ _) (cg n).continuousAt
      have := a'.sub b
      rw [one_smul, pg, sub_self] at this
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show ∫ s in t..t + T, g n s = (∫ s in (0 : ℝ)..t + T, g n s) - ∫ s in (0 : ℝ)..t, g n s
      rw [intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _)]
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    rw [this, zero_add]
  have level : ∀ n, Level V (l n) (P n) := fun n t => by
    have a : V t (P n) = ∫ s in (0 : ℝ)..T, V t (g n s) := (((V t).toContinuousLinearMap).intervalIntegral_comp_comm ((cg n).intervalIntegrable _ _)).symm
    have b : ∀ s, V t (g n s) = Kasner.phase (t * l n) • g n (s + t) := fun s => by
      show V t (Kasner.phase (-(s * l n)) • V s y) = Kasner.phase (t * l n) • Kasner.phase (-((s + t) * l n)) • V (s + t) y
      rw [map_smul, ← m.add, smul_smul, ← Kasner.phase_add, add_comm t s]
      congr 2; ring
    rw [a]
    simp only [b]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right, zero_add, add_comm T t, turn]
  -- The state is at right angles to all of these parts of itself.
  have none : ∀ s, ⟪y, g 0 s⟫_ℂ = 0 := Tunes.silent (T := T) (continuous_const.inner (cg 0)) (fun s => by rw [pg]) fun n => by
    have a : ⟪y, P (-n)⟫_ℂ = 0 := by
      have := (Submodule.mem_orthogonal _ _).mp hy (P (-n)) (Submodule.subset_span ⟨_, level _⟩)
      rw [← inner_conj_symm, this, map_zero]
    have b : ⟪y, P (-n)⟫_ℂ = ∫ s in (0 : ℝ)..T, ⟪y, g (-n) s⟫_ℂ := ((innerSL ℂ y).intervalIntegral_comp_comm ((cg (-n)).intervalIntegrable _ _)).symm
    rw [← a, b]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ * ⟪y, Kasner.phase (-(s * l 0)) • V s y⟫_ℂ = ⟪y, Kasner.phase (-(s * l (-n))) • V s y⟫_ℂ
    rw [inner_smul_right, inner_smul_right, ← mul_assoc]
    congr 1
    unfold Kasner.phase
    rw [← Complex.exp_add]
    congr 1
    show _ + -Complex.I * ((-(s * (-(Complex.arg z + 2 * Real.pi * (0 : ℤ)) / T)) : ℝ) : ℂ) = -Complex.I * ((-(s * (-(Complex.arg z + 2 * Real.pi * (-n : ℤ)) / T)) : ℝ) : ℂ)
    push_cast
    have := Complex.ofReal_ne_zero.mpr T0.ne'
    field_simp
    ring
  have := none 0
  rw [show g 0 0 = y by show Kasner.phase (-(0 * l 0)) • V 0 y = y; rw [zero_mul, neg_zero, Kasner.phase_zero, one_smul, m.none]] at this
  exact y0 (inner_self_eq_zero.mp this)

omit [CompleteSpace J] in
/-- A state with a sharp energy is one on which the energy operator is defined. -/
theorem level_gen {l : ℝ} {a : J} (h : Level V l a) : ∃ ha : a ∈ Dom V, gen V ⟨a, ha⟩ = (l : ℂ) • a := by
  refine gen_eq ?_
  have d : HasDerivAt (fun t : ℝ => Kasner.phase (t * l)) (-Complex.I * l) 0 := by
    have q : HasDerivAt (fun t : ℝ => -Complex.I * ((t * l : ℝ) : ℂ)) (-Complex.I * l) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const l).ofReal_comp.const_mul (-Complex.I)
      simpa using this
    have := q.cexp
    simpa [Kasner.phase] using this
  have := d.smul_const a
  rw [MulAction.mul_smul] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall h)

/-- Some question sees change, if there are two different energies that are not zero. -/
theorem sees (m : Motion V) (big : ¬FiniteDimensional ℂ J) {l l' : ℝ} {a b : J} (ha : Level V l a) (hb : Level V l' b) (a0 : a ≠ 0) (b0 : b ≠ 0) (l0 : l ≠ 0) (l0' : l' ≠ 0) (ne : l ≠ l')
    (ψ : Dom V →ₗ[ℂ] ℂ) (ψ0 : ψ ≠ 0) (still : ∀ t x, ψ (move V m.add t x) = ψ x) (k : ℕ) : ∃ c : Fin (k + 2) → Dom V, Sees (ins V) (gen V) ψ c := by
  have w := world m.none m.add m.cont still
  have dense : DenseRange (ins V) := m.all
  obtain ⟨da, ga⟩ := level_gen ha
  obtain ⟨db, gb⟩ := level_gen hb
  let y : Dom V := ⟨a, da⟩ + ⟨b, db⟩
  have two : ∀ μ : ℂ, gen V y ≠ μ • ins V y := fun μ h => by
    have e : ((l : ℂ) - μ) • a + ((l' : ℂ) - μ) • b = 0 := by
      have h' : (l : ℂ) • a + (l' : ℂ) • b = μ • (a + b) := by rw [← ga, ← gb, ← map_add]; exact h
      rw [sub_smul, sub_smul, sub_add_sub_comm, h', smul_add, sub_self]
    have x : ∃ x : ℝ, Kasner.phase (x * l) ≠ Kasner.phase (x * l') := by
      refine ⟨Real.pi / (l - l'), fun q => ?_⟩
      have s := sub_ne_zero.mpr ne
      obtain ⟨m, hm⟩ := phase_eq q
      rw [← mul_sub, div_mul_cancel₀ _ s] at hm
      have : (1 : ℝ) = 2 * m := by
        have p := Real.pi_pos
        exact mul_left_cancel₀ p.ne' (by linarith)
      have : (1 : ℤ) = 2 * m := by exact_mod_cast this
      omega
    obtain ⟨x, hx⟩ := x
    obtain ⟨e₁, e₂⟩ := pair ha hb a0 b0 hx e
    exact ne (Complex.ofReal_injective ((sub_eq_zero.mp e₁).trans (sub_eq_zero.mp e₂).symm))
  rcases fine m.none m.add dense ψ0 still with long | ⟨Ψ, P, e⟩
  · exact (endless dense long (fun μ => ⟨y, two μ⟩) k).1.nonempty
  · have h0 := Decided.zero w e dense
    have bigD : ¬FiniteDimensional ℂ (Dom V) := fun fd => big (by
      have : LinearMap.range (ins V).toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
        have c : IsClosed (LinearMap.range (ins V).toLinearMap : Set J) := Submodule.closed_of_finiteDimensional _
        have : x ∈ closure (LinearMap.range (ins V).toLinearMap : Set J) := dense x
        rwa [c.closure_eq] at this
      exact Module.Finite.of_surjective (ins V).toLinearMap (LinearMap.range_eq_top.mp this))
    have right : ∀ {l : ℝ} {a : J} (da : a ∈ Dom V), gen V ⟨a, da⟩ = (l : ℂ) • a → l ≠ 0 → ⟪Ψ, (⟨a, da⟩ : Dom V)⟫_ℂ = 0 := fun {l a} da ga l0 => by
      have q := Suffices.sym w Ψ ⟨a, da⟩
      rw [h0, inner_zero_left, ga, inner_smul_right] at q
      exact (mul_eq_zero.mp q).resolve_left (Complex.ofReal_ne_zero.mpr l0)
    rw [e]
    exact Measured.found dense (Suffices.sym w) h0 P bigD (z := y) (by rw [inner_add_right, right da ga l0, right db gb l0', add_zero]) two k

/-- **Time for as long as the universe is not again what it was.** Let the states with a sharp energy make up the universe. There may be infinitely many states, and two different energies that are not zero. Take any state `ψ` that never changes, and almost any question with two or more "yes" states. It sees time, and its bare readings tell the time in every interval shorter than `T`. -/
theorem emerges (m : Motion V) (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) (big : ¬FiniteDimensional ℂ J) {l l' : ℝ} {a b : J} (ha : Level V l a) (hb : Level V l' b) (a0 : a ≠ 0) (b0 : b ≠ 0) (l0 : l ≠ 0) (l0' : l' ≠ 0) (ne : l ≠ l')
    {T : ℝ} (T0 : 0 < T) (no : ∀ x, 0 < x → x < T → ¬Whole V x) (ψ : Dom V →ₗ[ℂ] ℂ) (ψ0 : ψ ≠ 0) (still : ∀ t x, ψ (move V m.add t x) = ψ x) (k : ℕ) :
    Sure {c : Fin (k + 2) → Dom V | Time V (ins V) ψ c ∧ Reads V (ins V) c T} := by
  have w := world m.none m.add m.cont still
  have room : ∃ v : Fin (k + 1 + 2) → J, LinearIndependent ℂ v := exists_linearIndependent_of_le_rank (by
    by_contra few
    push_neg at few
    exact big (Module.rank_lt_aleph0_iff.mp (few.trans (Cardinal.nat_lt_aleph0 _))))
  obtain ⟨P, hP, h⟩ := lasts w m.all full room T0 no
  have fs : Firm fun c : Fin (k + 2) → Dom V => Sees (ins V) (gen V) ψ c := ⟨sees m big ha hb a0 b0 l0 l0' ne ψ ψ0 still k, fun d hd c => (Decided.sees hd c).countable⟩
  refine ((fs.and hP).sure (Q := fun c => Sees (ins V) (gen V) ψ c ∧ ∀ x, |x| < T → asked V (ins V) c x = asked V (ins V) c 0 → x = 0) (fun c hc => ⟨hc.1, h c hc.2⟩) fun c z z0 q => ⟨sees_scale q.1 z0, fun x hx back => ?_⟩).mono fun c hc => ⟨time w hc.1, reads_of w T0 hc.2⟩
  rw [asked_scale c z0] at back
  exact q.2 x hx back

end motion

#print axioms any
#print axioms shows
#print axioms same
#print axioms lasts
#print axioms stops
#print axioms exactly
#print axioms rounds
#print axioms emerges
end HowLong
