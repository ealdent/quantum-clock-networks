import Formal.ClockTrialsConfidence

/-!
A common unknown date and a sign give a continuum of
inputs. A strict advantage everywhere cannot reveal an
exact answer that changes along either line of dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
open SpectralDirection
variable {I : Type} [Fintype I] {ω : I → ℝ} {c : I → ℂ} {label : I → J} {p : Table J}
variable {N : ℕ} {h : ℝ} {P : ℝ × Bool → Y}

def oriented (p : Table J) (x : ℝ × Bool) : Table J := offset p x.1 x.2

def questions (J : Type) (N : ℕ) (h : ℝ) (i : J × Fin N) : J × ℝ :=
  (i.1,i.2.val*h)

def Factors (ω : I → ℝ) (c : I → ℂ) (P : ℝ × Bool → Y) :=
  ∃ g : Bool → Y, (∀ x : ℝ × Bool, P x = g x.2) ∧ (Witness ω c ∨ g true = g false)

omit [Fintype I] in
theorem valid (v : Valid p) (x : ℝ × Bool) : Valid (oriented p x) := fun j _ => v j _

theorem continuous (r : Expansion label ω c p) (f : Bool) :
    Continuous (fun t => oriented p (t,f)) := by
  refine continuous_pi fun j => continuous_pi fun s => ?_
  have l (u : ℝ) : p j u =
      (Onset.signal (group label j) ω c u).re := by rw [← r.formula,Complex.ofReal_re]
  change Continuous (fun t => p j (t + if f then s else -s))
  simp_rw [l]
  unfold Onset.signal rotation
  fun_prop

theorem factor (r : Expansion label ω c p) (v : Valid p) (a : Better (oriented p) P) :
    Factors ω c P := by
  have k (t u : ℝ) (f : Bool) : P (t,f) = P (u,f) :=
    a.path (valid v) (fun z => (z,f)) (continuous r f) t u
  refine ⟨fun f => P (0,f),fun x => k x.1 0 x.2,?_⟩
  by_cases w : Witness ω c
  · exact Or.inl w
  right
  refine a.limit (valid v) (0,true) _ (fun δ d => ?_)
  obtain ⟨_,_,b⟩ := mirrors r w d
  obtain ⟨y,_,l⟩ := b 0
  exact ⟨(y-0,false),k _ _ _,l 0 true⟩

end ClockNetwork.ClockTrials
