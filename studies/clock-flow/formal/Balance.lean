import ClockFlow.Branches
import ClockFlow.Dynamics

/-! The proposed change on a bond is an independently chosen unitary.
Sum the actual stationary equation against a recovered cut. All interior
changes cancel once the smaller cuts have been treated. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset Complex
open scoped ComplexConjugate
variable {P V G : Type*} [DecidableEq V] {L : Law V} {E : P → Bond V}
    {o : V} {D : P → Finset V}

def inject (e : Bond V) (a b : ℂ) : V → ℂ :=
  (e.g*a) • (Pi.single e.a 1 : V → ℂ) + (e.g*b) • (Pi.single e.b 1 : V → ℂ)

theorem inject_pair (e : Bond V) (b : ℂ) : inject e (-b) b = b • (e.g • dip e) := by
  rw [inject,dip,smul_sub,smul_sub,smul_smul,smul_smul,mul_neg,neg_smul,mul_comm b]
  abel

variable [Fintype V]

theorem test_inject (e : Bond V) (d : V → ℂ) (a b : ℂ) :
    pairing d (inject e a b) = conj (d e.a)*(e.g*a)+conj (d e.b)*(e.g*b) :=
  pairing_right _ _ _ _ _

theorem test_cut (h : Simple L) (c : Family L E o D) (i : P) (x : V → ℂ) :
    pairing (lamp (D i)) (L x) = (E i).g * (x (E i).b-x (E i).a) := by
  rw [h.herm,(c.cut i).eqn,dip,smul_sub,sub_eq_add_neg,← neg_smul,pairing_left,map_neg,
    (c.cut i).real]
  ring

omit [DecidableEq V] in
theorem pairing_sum [Fintype P] (d : V → ℂ) (x : P → V → ℂ) :
    pairing d (∑ i, x i) = ∑ i, pairing d (x i) := by
  simp only [pairing,sum_apply,mul_sum]
  rw [sum_comm]

variable [Fintype P]

theorem incidence (h : Simple L) (c : Family L E o D) {x : V → ℂ} {a b : P → ℂ}
    (eq : L x = ∑ j, inject (E j) (a j) (b j)) (i : P)
    (ok : ∀ j, D j ⊂ D i → a j = -b j) :
    x (E i).b - x (E i).a = b i := by
  have t := test_cut h c i x
  rw [eq,pairing_sum,sum_eq_single i] at t
  · rw [test_inject,(c.cut i).start,(c.cut i).finish,map_zero,map_one,zero_mul,one_mul,
      zero_add] at t
    exact mul_left_cancel₀ (E i).live t.symm
  · intro j _ ne
    rw [test_inject,← (c.joint j i ne).2.1]
    by_cases mem : (E j).a ∈ D i
    · rw [ok j (c.parent.mp mem)]
      ring
    simp [lamp,mem]
  · simp

variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {U : P → G ≃ₗᵢ[ℂ] G} {X : V → G}

/-- Equality of vector rows, expressed against every linear functional.
At the two endpoints, replace -g I by -g U⁻¹ and -g U. -/
def Program (L : Law V) (E : P → Bond V) (U : P → G ≃ₗᵢ[ℂ] G) (X : V → G) :=
  ∀ f : G →ₗ[ℂ] ℂ, L (fun i => f (X i)) = ∑ j, inject (E j)
    (f ((U j).symm (X (E j).b) - X (E j).b)) (f (U j (X (E j).a) - X (E j).a))

theorem Program.edge (prog : Program L E U X) (h : Simple L) (c : Family L E o D) (i : P) :
    X (E i).b = U i (X (E i).a) := by
  suffices ∀ A : Finset V, ∀ i, D i = A → X (E i).b = U i (X (E i).a) from this _ i rfl
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro j hj
    apply ext_inner_left ℂ
    intro y
    let f := innerₛₗ ℂ y
    have p := incidence h c (prog f) j fun k lt => by
      have t := ih (D k) (hj ▸ lt) k rfl
      rw [t,LinearIsometryEquiv.symm_apply_apply,← neg_sub,map_neg]
    rw [map_sub] at p
    exact sub_left_inj.mp p

theorem Program.exact (prog : Program L E U X) (h : Simple L) (c : Family L E o D)
    (f : G →ₗ[ℂ] ℂ) :
    L (fun i => f (X i)) =
      ∑ j, f (X (E j).b-X (E j).a) • ((E j).g • dip (E j)) := by
  rw [prog f]
  apply sum_congr rfl
  intro i _
  rw [prog.edge h c i,LinearIsometryEquiv.symm_apply_apply,← neg_sub,map_neg,inject_pair]

end ClockFlow.Bonds
