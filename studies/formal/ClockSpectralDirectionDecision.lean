import Formal.ClockSpectralDirectionMirrors
import Formal.ClockSpectralDirectionInvariant
import Formal.ClockSpectralDirectionSamples

/-!
A decoder with a uniform positive tolerance exists exactly
when a translation invariant has a nonzero imaginary part.
Access to continuous traces does not enlarge this class.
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

def Fits (x y : J → Fin N → ℝ) (ε : ℝ) := ∀ j k, |x j k-y j k| ≤ ε

def Grid (p : J → ℝ → ℝ) (N : ℕ) (h : ℝ) :=
  ∃ D : (J → Fin N → ℝ) → Bool, ∃ ε > (0 : ℝ), ∀ t f x,
    Fits x (sample p N h t f) ε → D x = f

def Whole (p : J → ℝ → ℝ) :=
  ∃ D : (J → ℝ → ℝ) → Bool, ∃ ε > (0 : ℝ), ∀ t f x,
    (∀ j s, |x j s - offset p t f j s| ≤ ε) → D x = f

omit [Fintype I] in
theorem Grid.whole (e : Grid p N h) : Whole p := by
  obtain ⟨D,ε,d,y⟩ := e
  exact ⟨fun x => D (fun j k => x j (k.val*h)),ε,d,
    fun t f _ b => y t f _ fun j k => b j (k.val*h)⟩

theorem necessary (r : Expansion label ω c p) (e : Whole p) : Witness ω c := by
  by_contra w
  obtain ⟨D,ε,d,y⟩ := e
  obtain ⟨_,_,a⟩ := mirrors r w d
  obtain ⟨v,_,l⟩ := a 0
  have m := y 0 true _ (l 0 true)
  have b := y (v-0) false (offset p (v-0) false) (by simp [d.le])
  exact Bool.false_ne_true (b.symm.trans m)

theorem distinguish (r : Expansion label ω c p) (w : Enough label N)
    (q : Resolved label ω h) (a : Witness ω c) :
    ∃ ε > (0:ℝ), ∀ t u x, Fits x (sample p N h t true) ε →
      ¬ Fits x (sample p N h u false) ε := by
  obtain ⟨δ,d,y⟩ := apart a
  choose K b l using coefficient_bound r w q
  let B := (∑ i, K i) + 1
  have z : 0 < B := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (b i).le) one_pos
  let ε := δ/(2*B)
  have g : 0 < ε := by unfold ε; positivity
  refine ⟨ε,g,fun t u x m e => ?_⟩
  obtain ⟨i,p⟩ := y t u
  have s : K i < B := lt_add_of_le_of_pos
    (single_le_sum (f := K) (fun j _ => (b j).le) (mem_univ i)) one_pos
  apply (not_lt_of_ge p)
  apply (l i t u true false (ε+ε) ?_).trans_lt
  · apply (mul_lt_mul_of_pos_right s (add_pos g g)).trans_eq
    unfold ε
    field_simp
    norm_num
  intro j k
  refine (abs_sub_le _ (x j k) _).trans (add_le_add ?_ (e j k))
  rw [abs_sub_comm]
  exact m j k

theorem sufficient (r : Expansion label ω c p) (w : Enough label N)
    (q : Resolved label ω h) (a : Witness ω c) : Grid p N h := by
  obtain ⟨ε,l,b⟩ := distinguish r w q a
  refine ⟨fun x => decide (∃ t, Fits x (sample p N h t true) ε),ε,l,fun t f x m => ?_⟩
  cases f
  · exact decide_eq_false fun ⟨u,e⟩ => b u t x e m
  exact decide_eq_true ⟨t,m⟩

end ClockNetwork.SpectralDirection
