import Formal.ClockDirections

/-!
A general finite measurement is represented by a linear isometry
into a possibly larger output space and a set of accepted coordinates.
It can mix different inputs and rows coherently. The colors are left
untouched, and any classical dependence on them is specified explicitly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

section
variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Intervention
structure Probe (X Y : Type) [Fintype X] [Fintype Y] where
  act : (X → ℂ) →ₗ[ℂ] (Y → ℂ)
  unit : ∀ v, weight (act v) = weight v
  accept : Y → Prop

variable {B Y : Type} [Fintype B] [Fintype Y]
abbrev Visible (n : ℕ) [NeZero n] [Fact (2 < n)] (B : Type) :=
  Input n × Word (graph n) B

def sectionAt (u : Wave n q B) (a : Paint n q) (x : Visible n B) := u x.1 (a,x.2)
def sectionFor (v : Program.Wave (graph n) B) (t : ZMod n) (x : Visible n B) := v x.1 (t,x.2)

variable (K : Paint n q → Probe (Visible n B) Y)

def output (u : Wave n q B) (z : Paint n q × Y) := (K z.1).act (sectionAt u z.1) z.2
def observedBy (u : Wave n q B) := hit (fun z => (K z.1).accept z.2) (output K u)

theorem output_mass (u : Wave n q B) : weight (output K u) = mass u := by
  rw [weight,Fintype.sum_prod_type]
  change (∑ a, weight ((K a).act (sectionAt u a))) = _
  simp only [Probe.unit]
  simp only [sectionAt,weight,Fintype.sum_prod_type,mass]
  rw [sum_comm]

theorem output_distance (u v : Wave n q B) (c : ℂ) :
    weight (fun z => output K u z - c * output K v z) =
      sqDistance u (fun p a => c * v p a) := by
  rw [sqDistance,← output_mass K]
  congr 1
  funext z
  have k : sectionAt (fun p a => u p a - c * v p a) z.1 =
      sectionAt u z.1 - c • sectionAt v z.1 := rfl
  simp only [output,k,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem test_bound (u v : Wave n q B) (hu : mass u = 1) (hv : mass v = 1) (c : ℂ) :
    (observedBy K v - observedBy K u)^2 ≤ sqDistance u (fun p a => c * v p a) := by
  let P (z : Paint n q × Y) := (K z.1).accept z.2
  have h1 := (output_mass K u).trans hu
  have h2 := (output_mass K v).trans hv
  have k : hit (fun z => ¬ P z) (output K u) ≤ 1 - hit P (output K u) := by
    rw [projected,projected]
    exact (eq_sub_of_add_eq' ((total P _).trans h1)).le
  have z := with_loss P h2 le_rfl k c
  rw [h1,sub_self,zero_add,output_distance] at z
  exact z

end

open Intervention
variable {X Y : Type} [Fintype X] [Fintype Y]

def Probe.event (M : Probe X Y) (v : X → ℂ) := hit M.accept (M.act v)

def basis (P : X → Prop) : Probe X X := ⟨LinearMap.id,fun _ => rfl,P⟩

theorem Probe.scale (M : Probe X Y) (v : X → ℂ) (c : ℂ) :
    M.event (c • v) = Complex.normSq c * M.event v := by
  simp only [event,hit,map_smul,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

end ClockNetwork.Wall
