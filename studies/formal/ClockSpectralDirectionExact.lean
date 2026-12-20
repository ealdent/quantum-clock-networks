import Formal.ClockSpectralDirectionDecision

/-!
Exact identification has a different obstruction.
The reversing phases must occur on the orbit itself.
A finite grid already tests the exact criterion.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}
open Onset
variable {label : I → J} {p : J → ℝ → ℝ} {t h : ℝ} {f : Bool}
variable {N : ℕ} {u : ℝ} {g : Bool}
variable {i : I}

def Center (ω : I → ℝ) (c : I → ℂ) := ∃ v : ℝ, ∀ i, rotation (ω i) v = ratio c i

def Symmetric (p : J → ℝ → ℝ) := ∃ v : ℝ, ∀ j s, p j (v-s) = p j s

def Exact (p : J → ℝ → ℝ) (N : ℕ) (h : ℝ) :=
  ∃ D : (J → Fin N → ℝ) → Bool, ∀ t f, D (sample p N h t f) = f

theorem symmetric (r : Expansion label ω c p) (x : Center ω c) : Symmetric p := by
  obtain ⟨v,w⟩ := x
  refine ⟨v,fun j s => ?_⟩
  have l := reflected r (v := v) le_rfl (fun i => by simp [w i]) j s
  simpa [sub_eq_zero] using l

omit [Fintype I] in
theorem Exact.asymmetric (d : Exact p N h) : ¬ Symmetric p := by
  obtain ⟨D,m⟩ := d
  rintro ⟨v,l⟩
  have u : sample p N h v false = sample p N h 0 true := by
    ext j k
    simpa [sample,offset,sub_eq_add_neg] using l j (k.val*h)
  exact Bool.false_ne_true ((m v false).symm.trans ((congrArg D u).trans (m 0 true)))

omit [Fintype I] in
theorem align (e : amplitudes ω c t true i = amplitudes ω c u false i)
    (a : c i ≠ 0) : rotation (ω i) (u+t) = ratio c i := by
  simp only [amplitudes,if_true,Bool.false_eq_true,if_false,map_mul] at e
  rw [Onset.shift,ratio,eq_div_iff a]
  have b : rotation (ω i) u * conj (rotation (ω i) u) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mod_one,one_pow,Complex.ofReal_one]
  linear_combination rotation (ω i) u * e + conj (c i)*b

theorem collision (r : Expansion label ω c p) (w : Enough label N)
    (q : Resolved label ω h) (m : sample p N h t true = sample p N h u false) :
    Center ω c := by
  refine ⟨u+t,fun i => ?_⟩
  obtain ⟨_,_,l⟩ := coefficient_bound r w q i
  have d := l t u true false 0 (by simp [m])
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at d
  exact align d (r.active i)

theorem exact_test (r : Expansion label ω c p) (w : Enough label N)
    (q : Resolved label ω h) (e : ¬ Center ω c) : Exact p N h := by
  refine ⟨fun x => decide (∃ t, sample p N h t true = x),fun t f => ?_⟩
  cases f
  · exact decide_eq_false fun ⟨_,m⟩ => e (collision r w q m)
  exact decide_eq_true ⟨t,rfl⟩

end ClockNetwork.SpectralDirection
