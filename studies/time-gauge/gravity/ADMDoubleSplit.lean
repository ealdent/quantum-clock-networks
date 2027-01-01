import SplitProduct
import ADMSplit

/-! # The independently regulated Einstein-scalar products

The first (inner) generator has lapse M and separation e. The second
(outer) generator has lapse N and separation d. In the reverse product
both the generators and their displacements are exchanged. Limits are
on the entire complex polynomial wave domain at each smooth configuration.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 760000
variable (N M : R) (z : Q)

theorem kernel_joint : Region.JointAction ((kernel N).A z) := by
  intro f h i
  simp_rw [kinetic_pointwise]
  apply continuous_finset_sum
  intro j _
  exact ((smooth _).continuous.comp continuous_snd).mul (h j)

variable (F : Poly (Poly.Wide L)) (e : Point)

theorem outer_density (d x : Point) (i : J) :
    eval x (region.outerField (kernel M) (kernel N) z F (e,d) i) =
      ∑ j, symbolEntry N z (x+d) i j * region.wideKernel (kernel M) e z F x i (x+d) j := by
  rw [Region.outer_eval]
  simp only [Region.wideKernel]
  exact kinetic_pointwise N z (region.wideRow (kernel M) e z F x i) (x+d) i

def secondRow (x : Point) (i : J) :=
  (kernel N).A z (region.wideRow (kernel M) e z F x i)

theorem second_represents :
    Region.Represents (((region.wide (kernel M) e).mixed z F).comp ((kernel N).A z))
      (secondRow N M z F e) := by
  intro x i v
  rw [secondRow, show ∀ a b : Fields J, Wheeler.pairing a b = Wheeler.pairing b a from
    fun a b => by simp only [pairing_def, mul_comm], (kernel N).sym, Region.wideRow_action]
  rfl

theorem second_contact :
    GraphContact e (((region.wide (kernel M) e).diagonal z F).comp ((kernel N).A z)) :=
  (region.wide_contact (kernel M) e z F).precomp
    (fun s => Contact.Local.commutes (LinearMap.ext (kernel_multiplier N z s)))

theorem second_graph_test {v w : Fields J} (h : GraphSeparated e v w) :
    Wheeler.pairing ((region.wide (kernel M) e).secondMap z F ((kernel N).A z v)) w =
      Wheeler.pairing ((region.wide (kernel M) e).mixed z F ((kernel N).A z v)) w := by
  have a := (second_contact N M z F e).separated h
  rw [LinearMap.comp_apply] at a
  rw [Calculus.secondMap, LinearMap.add_apply, map_add, LinearMap.add_apply, a, zero_add]

theorem second_unique {T : Module.End ℝ (Fields J)} {K : Point → J → Fields J}
    (hk : Region.Represents T K)
    (hl : GraphContact e (((region.wide (kernel M) e).secondMap z F).comp ((kernel N).A z) - T)) :
    K = secondRow N M z F e := by
  have h := (second_contact N M z F e).sub hl
  rw [Calculus.secondMap, LinearMap.add_comp,
    show ∀ a b c : Module.End ℝ (Fields J), a - (a+b-c) = c-b from by intros; abel] at h
  exact (h.unique hk (second_represents N M z F e)).1

variable (u : Interaction) (Λ : ℝ) (ψ : Wave)

/-- The finite action first lands in bilocal functions on the very
same smooth configurations. Then the second action is evaluated at z. -/
def splitProduct (p : Point × Point) : Wave →ₗ[ℂ] ℂ :=
  region.doubleAction (kernel M) (kernel N) z (potentialDensity u Λ N) (potentialDensity u Λ M) p

theorem splitProduct_limit :
    Tendsto (fun p => splitProduct N M z u Λ p ψ) (𝓝[Nonresonant] 0)
      (𝓝 ((H u Λ N (H u Λ M ψ)).val z)) :=
  region.doubleAction_limit (kernel M) (kernel N) z
    (potentialDensity u Λ N) (potentialDensity u Λ M) ψ (kernel_joint N z)

/-- The same two independently displaced generators in the two orders. -/
def splitBracket (p : Point × Point) : Wave →ₗ[ℂ] ℂ :=
  splitProduct N M z u Λ p - splitProduct M N z u Λ p.swap

theorem splitBracket_limit :
    Tendsto (fun p => splitBracket N M z u Λ p ψ) (𝓝[Nonresonant] 0)
      (𝓝 (Complex.I * (S N M ψ).val z)) := by
  have h := (splitProduct_limit N M z u Λ ψ).sub
    ((splitProduct_limit M N z u Λ ψ).comp nonresonant_swap)
  have q : (H u Λ N (H u Λ M ψ)).val z - (H u Λ M (H u Λ N ψ)).val z =
      Complex.I * (S N M ψ).val z :=
    congrArg (fun r : Wave => r.val z) (DFunLike.congr_fun (HH u Λ N M) ψ)
  rw [q] at h
  exact h

/-- The displacements need no relative rate, direction or scale
hierarchy. Both orders are eventually off every contact graph. -/
theorem splitBracket_path {α : Type} {f : Filter α} (p : α → Point × Point)
    (hp : Tendsto p f (𝓝[Nonresonant] 0)) :
    (∀ᶠ t in f, GraphFree (p t) ∧ GraphFree (p t).swap) ∧
    Tendsto (fun t => splitBracket N M z u Λ (p t) ψ) f
      (𝓝 (Complex.I * (S N M ψ).val z)) :=
  ⟨(hp.eventually graphs_free).and ((nonresonant_swap.comp hp).eventually graphs_free),
    (splitBracket_limit N M z u Λ ψ).comp hp⟩

theorem splitBracket_axes :
    Tendsto (fun t : ℝ => splitBracket N M z u Λ (t • axis 0,t • axis 1) ψ)
      (𝓝[≠] 0) (𝓝 (Complex.I * (S N M ψ).val z)) :=
  (splitBracket_path N M z u Λ ψ _ distinct_axes).2

#print axioms kernel_joint
#print axioms outer_density
#print axioms second_represents
#print axioms second_contact
#print axioms second_graph_test
#print axioms second_unique
#print axioms splitProduct_limit
#print axioms splitBracket_limit
#print axioms splitBracket_path
#print axioms splitBracket_axes
end ADM.Quantum
