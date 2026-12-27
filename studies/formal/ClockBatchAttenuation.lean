import Formal.ClockBatchRange

/-!
Any positive amount of independent basis dephasing
fills the entire occupied coordinate subspace. This
holds even when some populations vanish, so full rank
on the entire Hilbert space is unnecessary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

open Abstain (fade)
variable {a : ℝ}

theorem faded (a : ℝ) (ρ : Mat Z) (v : Z → ℂ) (i : Z) :
    op (fade a ρ) v i = (a:ℂ) * op ρ v i + ((1-a:ℝ):ℂ) * (ρ i i * v i) := by
  rw [BinarySign.apply,BinarySign.apply]
  simp only [fade,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,add_mul,
    sum_add_distrib,mul_assoc,← mul_sum]
  simp [Matrix.diagonal_apply]

theorem faded_mean (h : State ρ) (a : ℝ) (v : Z → ℂ) :
    (dot v (op (fade a ρ) v)).re = a * (dot v (op ρ v)).re +
      (1-a) * ∑ i, Frozen.pop ρ i * ‖v i‖^2 := by
  simp only [dot,Complex.re_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [faded,mul_add,Complex.add_re,(Frozen.diagonal h i).1,
    mul_left_comm (conj (v i)) (a:ℂ),mul_left_comm (conj (v i)) ((1-a:ℝ):ℂ),
    mul_left_comm (conj (v i)) (Frozen.pop ρ i:ℂ),← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,Complex.ofReal_re]

theorem null (h : State ρ) (b : 0 ≤ a) (c : a < 1) (v : Z → ℂ) :
    op (fade a ρ) v = 0 ↔ ∀ i, 0 < Frozen.pop ρ i → v i = 0 := by
  constructor
  · intro e
    have r := faded_mean h a v
    rw [e,show dot v 0 = 0 by simp [dot],Complex.zero_re] at r
    have k : 0 ≤ (dot v (op ρ v)).re := h.positive.re_dotProduct_nonneg v
    let w := fun i => Frozen.pop ρ i * ‖v i‖^2
    have g (i) (_ : i ∈ univ) : 0 ≤ w i :=
      mul_nonneg (Frozen.diagonal h i).2 (sq_nonneg _)
    have u : (1-a)*∑ i, w i ≤ 0 := by
      unfold w;linarith only [r,mul_nonneg b k]
    have l : ∑ i, w i = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right u (sub_pos.mpr c)) (sum_nonneg g)
    intro i p
    by_contra m
    exact (mul_pos p (sq_pos_of_pos (norm_pos_iff.mpr m))).ne'
      ((sum_eq_zero_iff_of_nonneg g).mp l i (mem_univ _))
  intro e;funext i
  rw [BinarySign.apply]
  apply sum_eq_zero
  intro j _
  by_cases m : fade a ρ i j = 0
  · rw [m,zero_mul]
  have p := (Frozen.occupied (Abstain.source h b c.le) m).2
  rw [Frozen.pop,Abstain.diag] at p
  rw [e j p,mul_zero]

theorem stable (h : State ρ) (b : 0 ≤ a) (c : a < 1) (F : Z → ℝ) :
    Stable F (fade a ρ) univ := by
  rw [kernel (Abstain.source h b c.le).positive.isHermitian]
  intro g v e
  exact (null h b c _).mpr fun i p => by rw [(null h b c v).mp e i p,mul_zero]

theorem finite_noise (h : State ρ) (b : 0 ≤ a) (c : a < 1) (F : Z → ℝ)
    (s₀ : I → ℝ) (g : Effect M) (p : UnitPhases d) (f e : Bool) :
    chance M F (fade a ρ) s₀ d f = 0 ↔ chance M F (fade a ρ) s₀ d e = 0 :=
  ⟨even_known (Abstain.source h b c.le) (stable h b c F) g p s₀ f e,
   even_known (Abstain.source h b c.le) (stable h b c F) g p s₀ e f⟩

end ClockNetwork.Batch
