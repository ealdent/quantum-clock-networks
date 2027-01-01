import Accord
import Blank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fintype

/- **One small universe that has everything.** The other pages say what must be true if a universe without change has a time. This page checks that all of it can be true at once. It writes down a universe with `N` clocks and `n + 1` registers. The clocks and the registers do not act on each other. The universe is in one state that never changes. The clocks agree perfectly. The moments follow each other by a law. And the registers give the moments an order with a direction. The price is that the direction does not last: after the last moment the first one comes again, and all records but one are gone. -/
namespace Toy
open scoped InnerProductSpace ComplexConjugate

variable {N n : ℕ}

/-- Where all hands are, and which registers are written. -/
abbrev Place (N n : ℕ) := (Fin N → Fin (n + 1)) × (Fin (n + 1) → Bool)

/-- The states of the universe. -/
abbrev World (N n : ℕ) := EuclideanSpace ℂ (Place N n)

/-- All registers up to `k` are written, the others are blank. -/
def upto (k : Fin (n + 1)) : Fin (n + 1) → Bool := fun i => decide (i ≤ k)

theorem upto_inj : Function.Injective (upto (n := n)) := fun j k h => by
  have a := congrFun h j
  have b := congrFun h k
  simp only [upto, le_refl, decide_true] at a b
  exact le_antisymm (by simpa using a.symm) (by simpa using b)

/-- At the moment `k` all hands are at `k` and all registers up to `k` are written. -/
def label (k : Fin (n + 1)) : Place N n := (fun _ => k, upto k)

theorem label_inj : Function.Injective (label (N := N) (n := n)) := fun _ _ h => upto_inj (congrArg Prod.snd h)

/-- One step of the clocks: every hand goes one place further. -/
def clocks : Equiv.Perm (Place N n) := Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.addRight 1) (Equiv.refl _)

/-- One step of the registers. Nothing here depends on the clocks. -/
noncomputable def registers : Equiv.Perm (Place N n) := Equiv.prodCongr (Equiv.refl _) ((Equiv.addRight (1 : Fin (n + 1))).extendDomain (Equiv.ofInjective upto upto_inj))

/-- The movement that goes with a rearrangement of the places. -/
noncomputable def act (π : Equiv.Perm (Place N n)) : World N n ≃ₗᵢ[ℂ] World N n := (EuclideanSpace.basisFun _ ℂ).equiv (EuclideanSpace.basisFun _ ℂ) π

/-- A quantity that has the value `f q` at the place `q`. -/
noncomputable def quantity (f : Place N n → ℂ) : World N n →L[ℂ] World N n := ∑ q, f q • (innerSL ℂ (EuclideanSpace.basisFun _ ℂ q)).smulRight (EuclideanSpace.basisFun _ ℂ q)

/-- The state with everything at the place `q`. -/
noncomputable def at_ (q : Place N n) : World N n := EuclideanSpace.basisFun _ ℂ q

theorem act_at (π : Equiv.Perm (Place N n)) (q : Place N n) : act π (at_ q) = at_ (π q) := OrthonormalBasis.equiv_apply_basis _ _ _ _

theorem quantity_at (f : Place N n → ℂ) (q : Place N n) : quantity f (at_ q) = f q • at_ q := by
  rw [quantity, ContinuousLinearMap.sum_apply, Finset.sum_eq_single q]
  · simp only [at_, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply]
    rw [inner_self_eq_norm_sq_to_K, (EuclideanSpace.basisFun _ ℂ).orthonormal.1]
    simp
  · intro r _ h
    simp only [at_, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply]
    rw [(EuclideanSpace.basisFun _ ℂ).orthonormal.2 h, zero_smul, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The direction in which a hand at the place `k` points on a dial with `n + 1` marks. -/
noncomputable def points (k : Fin (n + 1)) : ℂ := Complex.exp ((2 * Real.pi * k / (n + 1) : ℝ) * Complex.I)

theorem points_norm (k : Fin (n + 1)) : ‖points k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The hand of the clock `i`. -/
noncomputable def hand (i : Fin N) : World N n →L[ℂ] World N n := quantity fun q => points (q.1 i)

/-- The question whether the register `i` is written. -/
noncomputable def record (i : Fin (n + 1)) : World N n →L[ℂ] World N n := quantity fun q => if q.2 i then 1 else 0

/-- The moment `k`. -/
noncomputable def moment (N : ℕ) {n : ℕ} (k : Fin (n + 1)) : World N n := (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) • at_ (label k)

/-- The state of the universe: the sum of its moments. -/
noncomputable def universe_ (N n : ℕ) : World N n := ∑ k, moment N k

theorem step_label (k : Fin (n + 1)) : clocks (N := N) (registers (label k)) = label (k + 1) := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [clocks, registers, label]
  · change (Equiv.addRight (1 : Fin (n + 1))).extendDomain (Equiv.ofInjective upto upto_inj) (upto k) = upto (k + 1)
    have h := Equiv.Perm.extendDomain_apply_image (Equiv.addRight (1 : Fin (n + 1))) (Equiv.ofInjective upto upto_inj) k
    simpa using h

/-- **The moments follow each other by a law.** -/
theorem law (k : Fin (n + 1)) : act clocks (act registers (moment N k)) = moment N (k + 1) := by
  rw [moment, map_smul, map_smul, act_at, act_at, step_label, moment]

/-- **The universe does not change.** -/
theorem unchanging : act clocks (act registers (universe_ N n)) = universe_ N n := by
  rw [universe_, map_sum, map_sum]
  simp only [law]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (moment N)

theorem apart (j k : Fin (n + 1)) (h : j ≠ k) : ⟪moment N j, moment N k⟫_ℂ = 0 := by
  rw [moment, moment, inner_smul_left, inner_smul_right, at_, at_, (EuclideanSpace.basisFun _ ℂ).orthonormal.2 (fun e => h (label_inj e)), mul_zero, mul_zero]

theorem root_pos : 0 < (√((n : ℝ) + 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- **The registers give the moments their order and its direction.** All that is shown on the page about records holds here. -/
theorem written : Blank.Written (universe_ N n) (moment N) record where
  sum := rfl
  differ := apart
  there i k h := by rw [moment, map_smul, record, quantity_at]; simp [label, upto, h]
  blank i k h := by rw [moment, map_smul, record, quantity_at]; simp [label, upto, not_le.mpr h]
  real k := by
    rw [moment]
    refine smul_ne_zero (Complex.ofReal_ne_zero.mpr root_pos.ne') fun h => ?_
    have := (EuclideanSpace.basisFun (Place N n) ℂ).orthonormal.1 (label k)
    rw [show EuclideanSpace.basisFun (Place N n) ℂ (label k) = 0 from h, norm_zero] at this
    exact zero_ne_one this

theorem moment_norm (k : Fin (n + 1)) : ‖moment N k‖ ^ 2 = 1 / ((n : ℝ) + 1) := by
  rw [moment, norm_smul, at_, (EuclideanSpace.basisFun _ ℂ).orthonormal.1, mul_one, Complex.norm_real, Real.norm_of_nonneg root_pos.le, inv_pow, Real.sq_sqrt (by positivity), one_div]

theorem whole : ‖universe_ N n‖ = 1 := by
  have h := Blank.weigh (written (N := N) (n := n)) Finset.univ
  have s : ‖universe_ N n‖ ^ 2 = 1 := by
    rw [universe_, h]
    simp only [moment_norm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp s

/-- **All clocks agree perfectly.** The agreement has the largest possible value. -/
theorem agree [NeZero N] : Accord.accord (hand (N := N) (n := n)) (universe_ N n) = 1 := by
  have N0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ (i : Fin N) (k : Fin (n + 1)), hand (N := N) i (moment N k) = points k • moment N k := fun i k => by
    rw [moment, map_smul, hand, quantity_at, smul_comm]
    rfl
  have m : ∀ i : Fin N, hand i (universe_ N n) = ∑ k, points k • moment N k := fun i => by
    rw [universe_, map_sum]
    exact Finset.sum_congr rfl fun k _ => h i k
  have e : Accord.mean (hand (N := N) (n := n)) (universe_ N n) = ∑ k, points k • moment N k := by
    rw [Accord.mean_apply]
    simp only [m]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ N0, one_smul]
  rw [← Accord.mean_sq, e]
  have w : Blank.Written (∑ k, points k • moment N k) (fun k => points k • moment N k) (record (N := N) (n := n)) := by
    have t := written (N := N) (n := n)
    refine ⟨rfl, fun j k g => ?_, fun i k g => ?_, fun i k g => ?_, fun k => ?_⟩
    · rw [inner_smul_left, inner_smul_right, t.differ j k g, mul_zero, mul_zero]
    · rw [map_smul, t.there i k g]
    · rw [map_smul, t.blank i k g, smul_zero]
    · refine smul_ne_zero (fun g => ?_) (t.real k)
      have := points_norm k
      rw [g, norm_zero] at this
      exact zero_ne_one this
  rw [Blank.weigh w Finset.univ]
  simp only [norm_smul, points_norm, one_mul, moment_norm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Everything at once.** There is a universe in one state that never changes, with clocks that do not act on the rest. Its clocks agree perfectly. It is the sum of moments that follow each other by a law. And the state alone says which moment is earlier: the record `i` comes with every record `j` exactly if `i` is not later than `j`. -/
theorem everything (N n : ℕ) [NeZero N] : ‖universe_ N n‖ = 1 ∧ act clocks (act registers (universe_ N n)) = universe_ N n ∧ Accord.accord (hand (N := N) (n := n)) (universe_ N n) = 1 ∧ (∀ k : Fin (n + 1), act clocks (act registers (moment N k)) = moment N (k + 1)) ∧
    ∀ i j : Fin (n + 1), record (N := N) i (record j (universe_ N n)) = record j (universe_ N n) ↔ i ≤ j :=
  ⟨whole, unchanging, agree, law, Blank.before written⟩

/-- **And the price.** After the last moment comes the first. Only the record `0` is left then. -/
theorem price : act clocks (act registers (moment N (Fin.last n))) = moment N 0 := by rw [law, Fin.last_add_one]

#print axioms upto_inj
#print axioms label_inj
#print axioms act_at
#print axioms quantity_at
#print axioms points_norm
#print axioms step_label
#print axioms law
#print axioms unchanging
#print axioms apart
#print axioms root_pos
#print axioms written
#print axioms moment_norm
#print axioms whole
#print axioms agree
#print axioms everything
#print axioms price
end Toy
