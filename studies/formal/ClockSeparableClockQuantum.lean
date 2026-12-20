import Formal.ClockSeparableClockScaled

/-!
For unrestricted joint states the two independent contrast
bounds suffice. Begin with arbitrary full-strength phases
and allow a classical choice between two such sources.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}
variable {modes : I → Bool → ℂ} {levels : I → ℝ}

def Make (r m : ℝ) (z : Bool → ℂ) :=
  ∃ ρ, State ρ ∧ Masked ρ ∧ Flat ρ ∧ Fits r ρ m z

theorem extreme (r : ℝ) (x : Bool → ℝ) : Make r 1 (fun j => spin (x j)) := by
  let β := x true - r*x false
  let v := state r β (x false)
  have h : ∀ i j, ray v (i,j) (i,j) = if i=j then 1/4 else 0 := by
    intro i j
    change v (i,j) * conj (v (i,j)) = _
    rw [Complex.mul_conj]
    by_cases e : i=j <;> simp [v,ToneRead.state,ToneRead.entry,e,ToneRead.flat]
  refine ⟨ray v,⟨ray_psd _,by rw [trace_ray,(ToneRead.fixed r β (x false)).2,Complex.ofReal_one]⟩,?_,?_,?_⟩
  · intro i j k l g
    left
    change v (i,j) * conj (v (k,l)) ≠ 0 at g
    by_cases e : i=j
    · exact ⟨e,by by_contra a;simp [v,ToneRead.state,ToneRead.entry,a] at g⟩
    simp [v,ToneRead.state,ToneRead.entry,e] at g
  · intro i
    simp [h]
  have e : (fun j => spin (x j)) =
      fun j => ((1:ℝ):ℂ) * harmonic r β (x false) j := by
    funext j
    cases j <;> simp [harmonic,DualTone.phase,DualTone.speed,β]
  rw [e,← rescaled]
  intro j s
  rw [prob_ray,one_mul]
  exact curve ..

theorem mix {a b x y : ℝ} {u v : Bool → ℂ} (p : 0 ≤ a)
    (q : 0 ≤ b) (d : a+b = 1) (f : Make r x u) (g : Make r y v) :
    Make r (a*x + b*y) (fun j => (a:ℂ)*u j + (b:ℂ)*v j) := by
  have e : Law ![a,b] := by
    exact ⟨by intro i;fin_cases i <;> simp [p,q],by simp [Fin.sum_univ_succ,d]⟩
  have h : ∀ i : Fin 2, Make r (![x,y] i) (![u,v] i) := by
    intro i
    fin_cases i
    · exact f
    exact g
  choose σ k l n t using h
  refine ⟨blend _ σ,blend_state e k,blend_masked _ l,balanced_blend e n,?_⟩
  simpa [Fin.sum_univ_succ] using blend_fits ![a,b] t

end ClockNetwork.SeparableClock
