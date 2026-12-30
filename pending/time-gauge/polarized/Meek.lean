import Entries
import Mathlib.Analysis.Calculus.Deriv.Inv

/- Taking a letter away at a point that moves. The result is a combination of finitely many fixed words. The coefficients are smooth and bounded functions of the point, as long as the point stays in the half-plane. -/
namespace Meek
open Swaps Mirror Weave Entries

/-- A coefficient that is smooth and bounded on a region. -/
def Calm (V : Set ℂ) (m : ℂ → ℂ) : Prop := DifferentiableOn ℂ m V ∧ ∃ C, ∀ ζ ∈ V, ‖m ζ‖ ≤ C

theorem Calm.const {V : Set ℂ} (k : ℂ) : Calm V fun _ => k := ⟨differentiableOn_const _, ‖k‖, fun _ _ => le_rfl⟩

theorem Calm.add {V : Set ℂ} {m n : ℂ → ℂ} (hm : Calm V m) (hn : Calm V n) : Calm V fun ζ => m ζ + n ζ := by
  obtain ⟨C, hC⟩ := hm.2
  obtain ⟨D, hD⟩ := hn.2
  exact ⟨hm.1.add hn.1, C + D, fun ζ h => (norm_add_le _ _).trans (add_le_add (hC ζ h) (hD ζ h))⟩

theorem Calm.mul {V : Set ℂ} {m n : ℂ → ℂ} (hm : Calm V m) (hn : Calm V n) : Calm V fun ζ => m ζ * n ζ := by
  obtain ⟨C, hC⟩ := hm.2
  obtain ⟨D, hD⟩ := hn.2
  exact ⟨hm.1.mul hn.1, C * D, fun ζ h => by
    rw [norm_mul]
    exact mul_le_mul (hC ζ h) (hD ζ h) (norm_nonneg _) ((norm_nonneg _).trans (hC ζ h))⟩

/-- One over a function that keeps a distance from zero. -/
theorem Calm.inv {V : Set ℂ} {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m V) {ε : ℝ} (e : 0 < ε) (far : ∀ ζ ∈ V, ε ≤ (m ζ).re) : Calm V fun ζ => (m ζ)⁻¹ := by
  refine ⟨hm.inv fun ζ h z => ?_, ε⁻¹, fun ζ h => ?_⟩
  · have := far ζ h
    rw [z, Complex.zero_re] at this
    linarith
  · rw [norm_inv]
    exact inv_anti₀ e ((far ζ h).trans (Complex.re_le_norm _))

/-- Combinations of fixed states with such coefficients. -/
inductive Tied (V : Set ℂ) : (ℂ → Acts) → Prop
  | const (s : Acts) : Tied V fun _ => s
  | add {f g : ℂ → Acts} : Tied V f → Tied V g → Tied V fun ζ => f ζ + g ζ
  | smul {m : ℂ → ℂ} (hm : Calm V m) {f : ℂ → Acts} : Tied V f → Tied V fun ζ => m ζ • f ζ
  | same {f g : ℂ → Acts} : Tied V f → (∀ ζ ∈ V, f ζ = g ζ) → Tied V g

variable {V : Set ℂ}

theorem Tied.map {f : ℂ → Acts} (h : Tied V f) (F : Acts →ₗ[ℂ] Acts) : Tied V fun ζ => F (f ζ) := by
  induction h with
  | const s => exact Tied.const _
  | add _ _ hf hg => simp only [map_add]; exact hf.add hg
  | smul hm _ hf => simp only [map_smul]; exact hf.smul hm
  | same _ e hf => exact hf.same fun ζ h => congrArg F (e ζ h)

/-- **An overlap of such combinations is a smooth and bounded function.** -/
theorem Tied.pair {f g : ℂ → Acts} (hf : Tied V f) (hg : Tied V g) (B : Acts →ₗ[ℂ] Acts →ₗ[ℂ] ℂ) : Calm V fun ζ => B (f ζ) (g ζ) := by
  induction hf with
  | const s =>
    induction hg with
    | const t => exact Calm.const _
    | add _ _ hf hg => simp only [map_add]; exact hf.add hg
    | smul hm _ hf => simp only [map_smul, smul_eq_mul]; exact hm.mul hf
    | same _ e hf =>
      obtain ⟨C, hC⟩ := hf.2
      exact ⟨hf.1.congr fun ζ h => by rw [e ζ h], C, fun ζ h => by
        have := hC ζ h
        simp only [e ζ h] at this
        exact this⟩
  | add _ _ hf hg => simp only [map_add, LinearMap.add_apply]; exact hf.add hg
  | smul hm _ hf => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact hm.mul hf
  | same _ e hf =>
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨hf.1.congr fun ζ h => by rw [e ζ h], C, fun ζ h => by
      have := hC ζ h
      simp only [e ζ h] at this
      exact this⟩

theorem wipe_word {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y V) (deep : ∀ ζ ∈ V, 1 / 2 ≤ (y ζ).re) (w : Word Place) : ∀ a b : Bool, Tied V fun ζ => wipe a b (y ζ) (word w) := by
  induction w with
  | nil =>
    intro a b
    have : ∀ ζ, wipe a b (y ζ) (word []) = if a = b then bare else 0 := fun ζ => wipe_bare a b (y ζ)
    simp only [this]
    exact Tied.const _
  | cons l r ih =>
    obtain ⟨⟨z, c⟩, d⟩ := l
    intro a b
    have hz := z.2
    have p : Calm V fun ζ => (y ζ + z.1 - 1)⁻¹ := Calm.inv ((hy.add_const z.1).sub_const 1) (ε := z.1.re - 1 / 2) (by linarith) fun ζ h => by
      rw [Complex.sub_re, Complex.add_re, Complex.one_re]
      linarith [deep ζ h]
    have q : Calm V fun ζ => (y ζ + z.1 + 1)⁻¹ := Calm.inv ((hy.add_const z.1).add_const 1) (ε := 1) one_pos fun ζ h => by
      rw [Complex.add_re, Complex.add_re, Complex.one_re]
      linarith [deep ζ h]
    have ne : ∀ ζ ∈ V, y ζ + z.1 - 1 ≠ 0 ∧ y ζ + z.1 + 1 ≠ 0 := fun ζ h => by
      constructor <;> intro e <;> have := congrArg Complex.re e <;> simp at this <;> linarith [deep ζ h]
    have c1 : Calm V fun ζ => 1 + (-1) * (y ζ + z.1 + 1)⁻¹ := (Calm.const 1).add ((Calm.const (-1)).mul q)
    have c2 : Calm V fun ζ => (1 / 2) * (y ζ + z.1 - 1)⁻¹ + (1 / 2) * (y ζ + z.1 + 1)⁻¹ := ((Calm.const (1 / 2)).mul p).add ((Calm.const (1 / 2)).mul q)
    have c4 : Calm V fun ζ => (1 / 2) * (y ζ + z.1 - 1)⁻¹ + (-1 / 2) * (y ζ + z.1 + 1)⁻¹ := ((Calm.const (1 / 2)).mul p).add ((Calm.const (-1 / 2)).mul q)
    have e : ∀ ζ ∈ V, ((y ζ + z.1) ^ 2 - 1)⁻¹ * ((y ζ + z.1) * (y ζ + z.1 - 1)) = 1 + (-1) * (y ζ + z.1 + 1)⁻¹ ∧ ((y ζ + z.1) ^ 2 - 1)⁻¹ * (y ζ + z.1) = (1 / 2) * (y ζ + z.1 - 1)⁻¹ + (1 / 2) * (y ζ + z.1 + 1)⁻¹
        ∧ ((y ζ + z.1) ^ 2 - 1)⁻¹ * (y ζ + z.1 - 1) = (y ζ + z.1 + 1)⁻¹ ∧ ((y ζ + z.1) ^ 2 - 1)⁻¹ = (1 / 2) * (y ζ + z.1 - 1)⁻¹ + (-1 / 2) * (y ζ + z.1 + 1)⁻¹ := fun ζ h => by
      obtain ⟨n1, n2⟩ := ne ζ h
      generalize y ζ + z.1 = s at *
      have f : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
      rw [f]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
    have put : ∀ (l : Place × Bool) (a b : Bool), Tied V fun ζ => Swaps.put l (wipe a b (y ζ) (word r)) := fun l a b => (ih a b).map _
    have main := ((put ((z, c), d) a b).smul c1).add ((put ((z, a), d) c b).smul c2)
    have extra := (((put ((z, c), true) a true).smul q).add ((put ((z, a), true) c true).smul c4)).add (((put ((z, c), false) a false).smul q).add ((put ((z, a), false) c false).smul c4))
    by_cases bd : b = d
    · refine (main.add extra).same fun ζ h => ?_
      obtain ⟨e1, e2, e3, e4⟩ := e ζ h
      rw [← put_word, wipe_put, if_pos bd, Fintype.sum_bool, smul_add, smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, e1, e2, e3, ← e4]
    · refine main.same fun ζ h => ?_
      obtain ⟨e1, e2, -, -⟩ := e ζ h
      rw [← put_word, wipe_put, if_neg bd, add_zero, smul_add, smul_smul, smul_smul, e1, e2]

/-- **Taking a letter away keeps such combinations.** -/
theorem Tied.wipe {f : ℂ → Acts} (h : Tied V f) {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y V) (deep : ∀ ζ ∈ V, 1 / 2 ≤ (y ζ).re) (a b : Bool) : Tied V fun ζ => Entries.wipe a b (y ζ) (f ζ) := by
  induction h with
  | const s =>
    induction s using every with
    | zero => simp only [map_zero]; exact Tied.const _
    | add x x' hx hx' => simp only [map_add]; exact hx.add hx'
    | mul k x hx => simp only [map_smul]; exact hx.smul (Calm.const k)
    | one w => exact wipe_word hy deep w a b
  | add _ _ hf hg => simp only [map_add]; exact hf.add hg
  | smul hm _ hf => simp only [map_smul]; exact hf.smul hm
  | same _ e hf => exact hf.same fun ζ h => by rw [e ζ h]

#print axioms Calm.const
#print axioms Calm.add
#print axioms Calm.mul
#print axioms Calm.inv
#print axioms Tied.map
#print axioms Tied.pair
#print axioms wipe_word
#print axioms Tied.wipe
end Meek
