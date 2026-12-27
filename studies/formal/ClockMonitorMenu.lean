import Formal.ClockMonitorEvents

/-!
The observable data of a pointer measurement are a
stochastic matrix with two sets of columns. Each pair
of columns across the flag obeys the same TV bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (f : ZMod d → Bool → ZMod d → ℝ) (b : ℝ) (see : Bool)
def mix (S : Finset (ZMod d)) (c : Bool) (j : ZMod d) := ∑ i ∈ S, f i c j
def feasible :=
  (∀ i c j, f i c j ∈ Set.Icc (0:ℝ) 1) ∧ (∀ c j, ∑ i, f i c j = 1) ∧
    (see = true ∨ ∀ i, f i true = f i false) ∧ ∀ S, close (mix f S) b
def menu (Y : Type) (i : ZMod d) := meter (f i) Y
variable (L : Model d X Y) (N : ZMod d → Test d Y) (r : Y → ℂ)
variable (h : weight r = 1) (z : 0 ≤ b)
def responseTable (N : ZMod d → Test d Y) (r : Y → ℂ) := fun i => chance (N i) r

theorem table_sum (S : Finset (ZMod d)) :
    chance (fun c => ∑ i ∈ S, N i c) r = mix (responseTable N r) S := by
  funext c j
  exact mean_sum _ _ _

omit [Fintype Y] [NeZero d] in
theorem menu_sum (S : Finset (ZMod d)) :
    (fun c => ∑ i ∈ S, menu f Y i c) = meter (mix f S) Y := by
  funext c
  apply LinearMap.ext
  intro u
  funext t
  simp only [menu,meter,LinearMap.sum_apply,sum_apply,paint_at,mix,
    Complex.ofReal_sum,sum_mul]

include h z in
theorem feasible_of (g : protectedAll L N b see) : feasible (responseTable N r) b see := by
  refine ⟨fun i => range (N i) r (g.1.1 i) h,sure N r h g.1,?_,fun S => ?_⟩
  · rcases g.2.1 with a|a
    · exact Or.inl a
    right
    intro i
    funext j
    rw [responseTable,chance,chance,a]
  rw [← table_sum]
  let α : Source d := Meter.ket 0
  have k : weight α = 1 := ket_unit _
  exact necessary L _ r α α k k h
    (fun c => grouped_effect _ S (fun i => g.1.1 i c) (g.1.2 c)) b z (g.2.2 α α k k S)

end ClockNetwork.Monitor
