import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/- What is done to the rest by asking questions is a family of matrices. When do only numbers commute with all of them? If this is so for one question, it is so for every question close enough, and for all but finitely many
   questions on every straight line through it. -/
namespace Enough
open Matrix Polynomial Filter Topology
open scoped ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

section ring
variable {R S : Type*} [CommRing R] [CommRing S]

/-- `A s` holds the products of the "yes" states at the reading `0` with those at the reading `s`. Then `done A s t` is, up to a factor, what the questions `0`, `t`, `s`, `0`, asked in this order, do to the rest. -/
def done (A : ℝ → Matrix m m R) (s t : ℝ) : Matrix m m R := (A 0).adjugate * A s * ((A 0).adjugate * A (t - s)) * ((A 0).adjugate * A (-t))

theorem done_map (f : R →+* S) (A : ℝ → Matrix m m R) (s t : ℝ) : (done A s t).map f = done (fun s => (A s).map f) s t := by
  have a : (A 0).adjugate.map f = ((A 0).map f).adjugate := RingHom.map_adjugate f _
  unfold done; simp only [Matrix.map_mul, a]

/-- The equations for a matrix `W` that commutes with `done A s t` for the pairs `(s, t)` in a finite set `F` and has a zero at the place `(o, o)`. -/
def table (F : Finset (ℝ × ℝ)) (o : m) (A : ℝ → Matrix m m R) : Matrix (Option (F × m × m)) (m × m) R := Matrix.of fun r b =>
  match r with
  | none => if b.1 = o then (if b.2 = o then 1 else 0) else 0
  | some (q, i, j) => (if b.1 = i then done A q.1.1 q.1.2 b.2 j else 0) - (if b.2 = j then done A q.1.1 q.1.2 i b.1 else 0)

theorem table_map (f : R →+* S) (F : Finset (ℝ × ℝ)) (o : m) (A : ℝ → Matrix m m R) : (table F o A).map f = table F o fun s => (A s).map f := by
  ext r b
  rcases r with _ | ⟨q, i, j⟩
  · show f (if b.1 = o then (if b.2 = o then 1 else 0) else 0) = if b.1 = o then (if b.2 = o then 1 else 0) else 0
    split_ifs <;> simp
  · show f ((if b.1 = i then done A q.1.1 q.1.2 b.2 j else 0) - (if b.2 = j then done A q.1.1 q.1.2 i b.1 else 0)) =
      (if b.1 = i then done (fun s => (A s).map f) q.1.1 q.1.2 b.2 j else 0) - (if b.2 = j then done (fun s => (A s).map f) q.1.1 q.1.2 i b.1 else 0)
    rw [← done_map]
    split_ifs <;> simp

theorem table_none (F : Finset (ℝ × ℝ)) (o : m) (A : ℝ → Matrix m m R) (W : Matrix m m R) : (table F o A *ᵥ fun b => W b.1 b.2) none = W o o := by
  show ∑ b : m × m, (if b.1 = o then (if b.2 = o then (1 : R) else 0) else 0) * W b.1 b.2 = W o o
  rw [Fintype.sum_prod_type]
  simp

theorem table_some (F : Finset (ℝ × ℝ)) (o : m) (A : ℝ → Matrix m m R) (W : Matrix m m R) (q : F) (i j : m) :
    (table F o A *ᵥ fun b => W b.1 b.2) (some (q, i, j)) = (W * done A q.1.1 q.1.2 - done A q.1.1 q.1.2 * W) i j := by
  show ∑ b : m × m, ((if b.1 = i then done A q.1.1 q.1.2 b.2 j else 0) - (if b.2 = j then done A q.1.1 q.1.2 i b.1 else 0)) * W b.1 b.2 = _
  simp only [sub_mul, Finset.sum_sub_distrib, sub_apply, mul_apply, ite_mul, zero_mul]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
end ring

/-- Only numbers commute with everything that the questions do to the rest. (Take away the number at the place `(o, o)`, and nothing is left.) -/
def Good (o : m) (A : ℝ → Matrix m m ℂ) : Prop := ∀ W : Matrix m m ℂ, (∀ s t, W * done A s t = done A s t * W) → W o o = 0 → W = 0

/-- Then finitely many of the questions are enough. -/
theorem finite {o : m} {A : ℝ → Matrix m m ℂ} (g : Good o A) : ∃ F : Finset (ℝ × ℝ), ∀ W : Matrix m m ℂ, (∀ q ∈ F, W * done A q.1 q.2 = done A q.1 q.2 * W) → W o o = 0 → W = 0 := by
  let K : Finset (ℝ × ℝ) → Submodule ℂ (Matrix m m ℂ) := fun F =>
    { carrier := {W | (∀ q ∈ F, W * done A q.1 q.2 = done A q.1 q.2 * W) ∧ W o o = 0}
      zero_mem' := ⟨fun q _ => by rw [zero_mul, mul_zero], rfl⟩
      add_mem' := fun {a b} ha hb => ⟨fun q hq => by rw [add_mul, mul_add, ha.1 q hq, hb.1 q hq], by rw [add_apply, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun z a ha => ⟨fun q hq => by rw [smul_mul_assoc, mul_smul_comm, ha.1 q hq], by rw [smul_apply, ha.2, smul_zero]⟩ }
  obtain ⟨F, hF⟩ : ∃ F, ∀ F', Module.finrank ℂ (K F) ≤ Module.finrank ℂ (K F') := by
    obtain ⟨n, ⟨F, hF⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ)) (Set.range fun F => Module.finrank ℂ (K F)) ⟨_, ∅, rfl⟩
    exact ⟨F, fun F' => by
      have := mn _ ⟨F', rfl⟩
      rw [← hF] at this
      exact not_lt.mp this⟩
  refine ⟨F, fun W h h0 => ?_⟩
  by_contra W0
  have : ∃ s t, W * done A s t ≠ done A s t * W := by
    by_contra q; push_neg at q
    exact W0 (g W q h0)
  obtain ⟨s, t, n⟩ := this
  have lt : K (insert (s, t) F) < K F := by
    refine lt_of_le_of_ne (fun a ha => ⟨fun q hq => ha.1 q (Finset.mem_insert_of_mem hq), ha.2⟩) fun e => ?_
    have : W ∈ K (insert (s, t) F) := by rw [e]; exact ⟨h, h0⟩
    exact n (this.1 (s, t) (Finset.mem_insert_self _ _))
  exact absurd (hF (insert (s, t) F)) (not_le.mpr (Submodule.finrank_lt_finrank_of_lt lt))

/-- One determinant that decides. -/
theorem decide {o : m} {A : ℝ → Matrix m m ℂ} (g : Good o A) : ∃ F : Finset (ℝ × ℝ), ((table F o A)ᴴ * table F o A).det ≠ 0 ∧ ∀ B : ℝ → Matrix m m ℂ, ((table F o A)ᴴ * table F o B).det ≠ 0 → Good o B := by
  obtain ⟨F, hF⟩ := finite g
  have zero : ∀ (B : ℝ → Matrix m m ℂ) (w : m × m → ℂ), table F o B *ᵥ w = 0 ↔ (∀ q ∈ F, (of fun i j => w (i, j)) * done B q.1 q.2 = done B q.1 q.2 * of fun i j => w (i, j)) ∧ w (o, o) = 0 := fun B w => by
    have e₀ := table_none F o B (of fun i j => w (i, j))
    have e₁ := table_some F o B (of fun i j => w (i, j))
    constructor
    · intro h
      simp only [of_apply, Prod.mk.eta, h, Pi.zero_apply] at e₀ e₁
      exact ⟨fun q hq => sub_eq_zero.mp (ext fun i j => (e₁ ⟨q, hq⟩ i j).symm), e₀.symm⟩
    · rintro ⟨h₁, h₀⟩
      funext r
      rcases r with _ | ⟨q, i, j⟩
      · simpa only [of_apply, Prod.mk.eta, h₀] using e₀
      · have := e₁ q i j
        rw [h₁ q.1 q.2, sub_self] at this
        simpa only [of_apply, Prod.mk.eta] using this
  refine ⟨F, fun d => ?_, fun B d W h h0 => ?_⟩
  · obtain ⟨w, w0, hw⟩ := exists_mulVec_eq_zero_iff.mpr d
    obtain ⟨a, b⟩ := (zero A w).mp ((conjTranspose_mul_self_mulVec_eq_zero _ _).mp hw)
    have := hF _ a b
    exact w0 (funext fun p => congrFun (congrFun this p.1) p.2)
  · by_contra W0
    refine d (exists_mulVec_eq_zero_iff.mp ⟨fun b => W b.1 b.2, fun z => W0 (ext fun i j => congrFun z (i, j)), ?_⟩)
    rw [← mulVec_mulVec, (zero B fun b => W b.1 b.2).mpr ⟨fun q _ => h q.1 q.2, h0⟩, mulVec_zero]

/-- **Close by.** -/
theorem near {o : m} {A : ℝ → Matrix m m ℂ} (g : Good o A) {B : ℕ → ℝ → Matrix m m ℂ} (l : ∀ s, Tendsto (fun n => B n s) atTop (𝓝 (A s))) : ∀ᶠ n in atTop, Good o (B n) := by
  obtain ⟨F, d, h⟩ := decide g
  have ad : Tendsto (fun n => (B n 0).adjugate) atTop (𝓝 (A 0).adjugate) :=
    ((continuous_id (X := Matrix m m ℂ)).matrix_adjugate.tendsto (A 0)).comp (l 0)
  have dn : ∀ s t, Tendsto (fun n => done (B n) s t) atTop (𝓝 (done A s t)) := fun s t => ((ad.mul (l s)).mul (ad.mul (l (t - s)))).mul (ad.mul (l (-t)))
  have at_ : ∀ s t i j, Tendsto (fun n => done (B n) s t i j) atTop (𝓝 (done A s t i j)) := fun s t i j => ((continuous_id.matrix_elem i j).tendsto (done A s t)).comp (dn s t)
  have tb : Tendsto (fun n => table F o (B n)) atTop (𝓝 (table F o A)) := by
    refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun b => ?_
    rcases r with _ | ⟨q, i, j⟩
    · exact tendsto_const_nhds
    · refine Tendsto.sub ?_ ?_
      · by_cases c : b.1 = i
        · simp only [c, if_true]; exact at_ _ _ _ _
        · simp only [c, if_false]; exact tendsto_const_nhds
      · by_cases c : b.2 = j
        · simp only [c, if_true]; exact at_ _ _ _ _
        · simp only [c, if_false]; exact tendsto_const_nhds
  have pr : Tendsto (fun n => (table F o A)ᴴ * table F o (B n)) atTop (𝓝 ((table F o A)ᴴ * table F o A)) :=
    ((continuous_const (y := (table F o A)ᴴ)).matrix_mul continuous_id).continuousAt.tendsto.comp tb
  have := ((continuous_id (X := Matrix (m × m) (m × m) ℂ)).matrix_det.tendsto _).comp pr
  filter_upwards [this.eventually_ne d] with n hn
  exact h _ hn

/-- **On a line.** Let the products depend on a number `x` as polynomials, and let one value of `x` be good. Then all but finitely many are. -/
theorem line {o : m} {P : ℝ → Matrix m m ℂ[X]} {x₀ : ℝ} (g : Good o fun s => (P s).map (evalRingHom (x₀ : ℂ))) : {x : ℝ | ¬Good o fun s => (P s).map (evalRingHom (x : ℂ))}.Finite := by
  obtain ⟨F, d, h⟩ := decide g
  let T := (table F o fun s => (P s).map (evalRingHom (x₀ : ℂ)))ᴴ
  let p : ℂ[X] := (T.map (C : ℂ →+* ℂ[X]) * table F o P).det
  have ep : ∀ x : ℝ, p.eval (x : ℂ) = (T * table F o fun s => (P s).map (evalRingHom (x : ℂ))).det := fun x => by
    have cc : (T.map (C : ℂ →+* ℂ[X])).map (evalRingHom (x : ℂ)) = T := by ext i j; simp
    rw [← table_map, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, cc]
  have p0 : p ≠ 0 := fun z => d (by
    have := ep x₀
    rw [z, eval_zero] at this
    exact this.symm)
  refine (p.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset fun x hx => ?_
  by_contra r
  exact hx (h _ (by rw [← ep]; exact fun z => r (by simp [p0, z])))

#print axioms finite
#print axioms decide
#print axioms near
#print axioms line
end Enough
