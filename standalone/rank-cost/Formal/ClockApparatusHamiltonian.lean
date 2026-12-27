import Formal.ClockApparatusEdges

/-!
Evaluate the total Hamiltonian between the two probes.
Center the device energy halfway between the endpoints
of the preparation term to control the second moment.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Selection Witness

variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (v w : Flag.Window d → ℂ)
theorem matrix_element :
    dot (probe A B false v) (Offset.law A B φ ψ (probe A B true w)) = -2*link v w := by
  simp only [Offset.law,LinearMap.add_apply,dot_add_r,sourceTerm,Offset.form,edge_total,
    private_zero,add_zero]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)
def system :=
  Offset.joint (left P d) (right P d) φ ψ (deviceEnergy G d) a

theorem system_herm (s : SymmetricOp G) : SymmetricOp (system φ ψ P a) :=
  joint_sym _ _ _ _ _ _ (conserves P s d).herm

def input := probe (left P d) (right P d)
theorem across (e : ℝ) :
    dot (input P (d:=d) false v) (miss (system φ ψ P a) e (input P true w)) =
      -2*(a:ℂ)*link v w := by
  unfold input
  rw [Witness.miss,dot_sub_r,dot_scale_r,different,system,Offset.joint,LinearMap.add_apply,
    LinearMap.smul_apply,dot_add_r,dot_scale_r,matrix_element,
    show liftDevice _ _ = _ from probe_energy true w P,dot_scale_r,different]
  ring

theorem controlled (p : Offset.Top) (h : weight φ = 1) (k : weight ψ = 1)
    (s : Bool) (u : weight v = 1) :
    Witness.error (system φ ψ P a) (Register.total d δ+a*p.level/2) (input P s v) ≤
      (a*p.level/2)^2 := by
  let K := Offset.law (left P d) (right P d) φ ψ
  let x := input P s v
  have b : 0 < p.level := by linarith [p.low]
  have t := Offset.half K (a:=a) (Offset.symmetric _ _ φ ψ) b (Offset.positive _ _ φ ψ)
    (form_bound _ _ φ ψ p h k) x
  have m : weight x = 1 := (probe_mass _ _ s v).trans u
  have r : miss (system φ ψ P a) (Register.total d δ+a*p.level/2) x =
      Offset.shift K a (a*p.level/2) x := by
    have q : liftDevice (deviceEnergy G d) x = (Register.total d δ:ℂ) • x :=
      probe_energy s v P
    rw [Witness.miss,system,Offset.joint,LinearMap.add_apply,q,Complex.ofReal_add,add_smul,
      Offset.shift,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.id_apply]
    abel
  rw [m,mul_one] at t
  change weight (miss _ _ x) ≤ _
  rw [r]
  exact t

end ClockNetwork.Apparatus
