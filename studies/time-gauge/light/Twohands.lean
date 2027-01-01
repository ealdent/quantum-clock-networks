import Cellcourse
import Newround

/- **A slow wave and a fast wave as two hands of one clock.** The fast wave has `q` times the frequency of the slow one. `pair s a` are the marks `s` of the slow wave and `a` of the fast wave. A history begins at `pair 0 a` and goes on to `pair j (a + j q)`. `hands` puts `Cellcourse.histories` into this form. `even_chance` says that all marks of a history have nearly the same chance. `rounds_differ` says that the same mark of the fast wave, found with the mark of the slow wave `r` rounds later, belongs to another state of the matter. -/
namespace Twohands
open MeasureTheory ContinuousLinearMap Cells Cellrest Goodcuts Cellcourse
open OneTime (turn turn_norm)
open Waveclocks (energy)
open Asklight (acts)
open Bodycourse Drifting Onedipole Norepeat Newround
open Standstill (acts)

/-- The frequencies in units of the slow one: `false` is the slow wave, `true` the fast one. -/
def rate (q : ℕ) : Bool → ℕ := fun k => if k then q else 1

/-- The marks `s` of the slow wave and `a` of the fast wave. -/
def pair (s a : ℕ) : Bool → ℕ := fun k => if k then a else s

/-- The two classical waves that belong to the cell `c`, if the fast wave begins with the mark `a`. A single quantum of the wave `k` has the strength `g k`. -/
noncomputable def waves (g : Bool → ℝ) (J : ℕ) (c : Bool → ℕ) (a : ℕ) : ℝ × ℝ × ℝ := (2 * (g false * √(c false : ℝ)), 2 * (g true * √(c true : ℝ)), a * (Real.pi / J))

theorem step_pair (q a j : ℕ) : step (rate q) (pair 0 a) j = pair j (a + j * q) := by
  funext k
  cases k <;> simp [step, rate, pair]

theorem firsts_sum {J : ℕ} (F : (Bool → ℕ) → ℝ) : ∑ β ∈ firsts Bool false J, F β = ∑ a ∈ Finset.range (2 * J), F (pair 0 a) := by
  refine (Finset.sum_nbij' (fun a => pair 0 a) (fun β => β true) (fun a ha => ?_) (fun β hβ => ?_) (fun a _ => rfl) (fun β hβ => ?_) fun a _ => rfl).symm
  · refine Finset.mem_filter.mpr ⟨dials_mem.mpr fun k => ?_, rfl⟩
    have := Finset.mem_range.mp ha
    cases k
    · show 0 < 2 * J
      omega
    · exact this
  · exact Finset.mem_range.mpr (dials_mem.mp (Finset.mem_filter.mp hβ).1 true)
  · funext k
    cases k
    · exact (Finset.mem_filter.mp hβ).2.symm
    · rfl

theorem dials_sum (J : ℕ) (F : (Bool → ℕ) → ℝ) : ∑ b ∈ dials Bool J, F b = ∑ j ∈ Finset.range (2 * J), ∑ a ∈ Finset.range (2 * J), F (pair j a) := by
  rw [← Finset.sum_product' (Finset.range (2 * J)) (Finset.range (2 * J)) fun j a => F (pair j a)]
  refine Finset.sum_nbij' (fun b => (b false, b true)) (fun p => pair p.1 p.2) (fun b hb => ?_) (fun p hp => ?_) (fun b _ => ?_) (fun p _ => rfl) fun b _ => ?_
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (dials_mem.mp hb false), Finset.mem_range.mpr (dials_mem.mp hb true)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    refine dials_mem.mpr fun k => ?_
    cases k
    · exact Finset.mem_range.mp h1
    · exact Finset.mem_range.mp h2
  · funext k
    cases k <;> rfl
  · congr 1
    funext k
    cases k <;> rfl

/-- A sum over one round does not depend on where it begins. -/
theorem round_sum {m : ℕ} {G : ℕ → ℝ} (per : ∀ x, G (x + m) = G x) (k : ℕ) : ∑ a ∈ Finset.range m, G (a + k) = ∑ a ∈ Finset.range m, G a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have a := Finset.sum_range_succ (fun a => G (a + k)) m
    have b := Finset.sum_range_succ' (fun a => G (a + k)) m
    rw [a] at b
    have c : G (m + k) = G (0 + k) := by rw [add_comm m k, per, zero_add]
    rw [c] at b
    have e : ∀ x, x + 1 + k = x + (k + 1) := fun x => by ring
    simp only [e] at b
    linarith

/-- Two lists of states that are near each other have nearly the same squares. -/
theorem lists_near {ι V : Type*} [NormedAddCommGroup V] (I : Finset ι) (x z : ι → V) {η : ℝ} (η0 : 0 ≤ η) (one : ∑ i ∈ I, ‖x i‖ ^ 2 ≤ 1) (near : ∑ i ∈ I, ‖x i - z i‖ ^ 2 ≤ η ^ 2) : ∑ i ∈ I, (‖x i‖ + ‖z i‖) * ‖x i - z i‖ ≤ 2 * η + η ^ 2 := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖x i‖) fun i => ‖x i - z i‖
  have b : (∑ i ∈ I, ‖x i‖ * ‖x i - z i‖) ^ 2 ≤ η ^ 2 := a.trans ((mul_le_mul one near (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (one_mul _))
  have c := (abs_le.mp (abs_le_of_sq_le_sq b η0)).2
  have d : ∑ i ∈ I, (‖x i‖ + ‖z i‖) * ‖x i - z i‖ ≤ ∑ i ∈ I, (2 * (‖x i‖ * ‖x i - z i‖) + ‖x i - z i‖ ^ 2) := Finset.sum_le_sum fun i _ => by
    have k : ‖z i‖ ≤ ‖x i‖ + ‖x i - z i‖ := by
      have := norm_sub_le (x i) (x i - z i)
      rwa [sub_sub_cancel] at this
    have := mul_le_mul_of_nonneg_right k (norm_nonneg (x i - z i))
    nlinarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at d
  linarith

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- If the matter feels all waves by one quantity `d`, the force is that of two classical waves. -/
theorem force_two {d : W →L[ℂ] W} (sym : adjoint d = d) (g : Bool → ℝ) (f₀ : ℝ) (q J a : ℕ) (c : Bool → ℕ) (t : ℝ) : force c (fun k => (g k : ℂ) • d) (go (fun k => rate q k * f₀) (angle J (pair 0 a)) t) = (two f₀ q (waves g J c a) t : ℂ) • d := by
  have e : ∀ θ : ℝ, turn θ + turn (-θ) = ((2 * Real.cos θ : ℝ) : ℂ) := fun θ => by
    rw [turn, turn]
    push_cast
    rw [Complex.two_cos]
  have one : ∀ k θ, (√(c k : ℝ) : ℂ) • (turn θ • ((g k : ℂ) • d) + turn (-θ) • adjoint ((g k : ℂ) • d)) = ((2 * (g k * √(c k : ℝ)) * Real.cos θ : ℝ) : ℂ) • d := fun k θ => by
    rw [LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal, ← add_smul, e, smul_smul, smul_smul]
    push_cast
    ring_nf
  have s1 : go (fun k => rate q k * f₀) (angle J (pair 0 a)) t false = f₀ * t := by simp [go, angle, pair, rate]
  have s2 : go (fun k => rate q k * f₀) (angle J (pair 0 a)) t true = q * f₀ * t + a * (Real.pi / J) := by simp [go, angle, pair, rate]; ring
  simp only [force, one]
  rw [Fintype.sum_bool, s1, s2, ← add_smul, ← Complex.ofReal_add, two, waves]
  congr 2
  ring

/-- **The two hands show one history** for each cell and each mark `a` with which the fast wave begins. -/
theorem hands {f₀ E X : ℝ} (f0 : 0 < f₀) {q : ℕ} {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {g : Bool → ℝ} {Φ : (Bool →₀ ℕ) → W} (plain : ∀ n, ((E - energy (fun k => rate q k * f₀) n : ℝ) : ℂ) • Φ n - h (Φ n) = Asklight.acts (fun k => (g k : ℂ) • d) Φ n) {J : ℕ} (J0 : J ≠ 0) (C : Finset (Bool → ℕ))
    (small : ∀ z : Bool → ℂ, (∀ k, ‖z k‖ = 1) → ∑ c ∈ C, ∑ m ∈ box J c, ‖∑ k, (more J c (fun k => (g k : ℂ) • d) Φ z k m + less J c (fun k => (g k : ℂ) • d) Φ z k m)‖ ^ 2 ≤ X) :
    ∃ ψ : (Bool → ℕ) → ℕ → ℝ → W, (∀ c a, ψ c a 0 = left J Φ c (pair 0 a) ∧ (∀ t, ‖ψ c a t‖ = ‖ψ c a 0‖) ∧ Runs h d (two f₀ q (waves g J c a)) (ψ c a)) ∧
      ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), ‖turn (-E * (j * (Real.pi / (J * f₀)))) • left J Φ c (pair j (a + j * q)) - ψ c a (j * (Real.pi / (J * f₀)))‖ ^ 2 ≤ (2 * Real.pi / f₀) ^ 2 * X := by
  obtain ⟨ψ, hψ, all⟩ := histories (k₀ := false) f0 (show rate q false = 1 from rfl) self plain J0 C small
  refine ⟨fun c a => ψ c (pair 0 a), fun c a => ⟨(hψ c _).1, (hψ c _).2.1, fun t => ?_⟩, le_trans (le_of_eq ?_) all⟩
  · refine ((hψ c (pair 0 a)).2.2 t).congr_deriv ?_
    rw [force_two sym]
    rfl
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [firsts_sum]
    simp only [step_pair]

omit [CompleteSpace W] in
/-- All marks of one cell, ordered by their histories. -/
theorem by_history {J : ℕ} (J0 : J ≠ 0) (q : ℕ) (Φ : (Bool →₀ ℕ) → W) (c : Bool → ℕ) : ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), ‖left J Φ c (pair j (a + j * q))‖ ^ 2 = ∑ n ∈ box J c, ‖Φ n‖ ^ 2 := by
  rw [← whole J0, dials_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine round_sum (G := fun a => ‖left J Φ c (pair j a)‖ ^ 2) (fun a => ?_) (j * q)
  simp only
  rw [left_back J0 Φ c (b' := pair j a) fun k => ?_]
  cases k <;> simp [pair]

#print axioms step_pair
#print axioms firsts_sum
#print axioms dials_sum
#print axioms round_sum
#print axioms lists_near
#print axioms force_two
#print axioms hands
#print axioms by_history
end Twohands
