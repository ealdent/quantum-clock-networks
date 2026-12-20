import Formal.ClockLampDirectionRobust

/-!
Each of the three lines has a nonzero fixed magnitude.
The finite filter error can therefore be converted to a
relative tolerance uniform in the unknown offset.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
variable {r ε : ℝ} {e : Edge}

theorem absolute (α β : ℂ) (a t : ℝ) (f : Bool) (e : Edge) :
    ‖data α β a t f e‖ = ‖line α β e‖ := by
  unfold data
  split <;> simp only [shifted,RCLike.norm_conj,norm_mul,mod_one,mul_one]

def Close (x : Fin 14 → ℝ) (α β : ℂ) (a h t : ℝ) (f : Bool) (ε : ℝ) :=
  ∀ i : Fin 14, |x i - record α β a h t f i.val| ≤ ε

def Estimate (L : (Fin 14 → ℝ) → ℂ) (e : Edge) (α β : ℂ) (a h r ε : ℝ) :=
  ∀ (x : Fin 14 → ℝ) (t : ℝ) (f : Bool), Close x α β a h t f ε →
    ‖L x - data α β a t f e‖ ≤ r*‖data α β a t f e‖

theorem one_line (o : Setting α β) (p : Resolved a h) (j : e ∈ lines)
    (d : line α β e ≠ 0) (g : 0 < r) :
    ∃ (L : (Fin 14 → ℝ) → ℂ) (ε : ℝ), 0 < ε ∧ Estimate L e α β a h r ε := by
  obtain ⟨D,K,q,b,w⟩ := recover p j
  let pad := fun (x : Fin 14 → ℝ) (n : ℕ) => if i : n < 14 then (x ⟨n,i⟩:ℂ) else 0
  let η := r*‖line α β e‖/K
  refine ⟨fun x => D (pad x),η,div_pos (mul_pos g (norm_pos_iff.mpr d)) q,fun x t f c => ?_⟩
  have l := b (pad x) (fun k => (record α β a h t f k:ℂ)) η (fun k m => by
    rw [show pad x k = (x ⟨k,m⟩:ℂ) by simp [pad,m],← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    exact c ⟨k,m⟩)
  rw [form o,w,show K*η = r*‖line α β e‖ from mul_div_cancel₀ _ q.ne'] at l
  rw [absolute]
  exact l

theorem Close.smaller {x : Fin 14 → ℝ} {f : Bool} (b : Close x α β a h t f ε) (k : ε ≤ r) :
    Close x α β a h t f r := fun i => (b i).trans k

end ClockNetwork.LampDirection
