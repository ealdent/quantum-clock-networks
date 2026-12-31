import SliceCausalBase
import SliceMean

/-! # Local readings that inherit componentwise cross-commutation -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped Topology

variable {ι : Type*} {A : Type*} [NormedRing A]
variable {R : ι → ℝ → X → A} {t s : ℝ} {F H : X → A}

/-- At each spatial point the operator belongs to the double commutant of the
chosen local components. There is no commutativity assumption among them. -/
def LocalRead (R : ι → ℝ → X → A) (t : ℝ) (F : X → A) : Prop :=
  ∀ x ∈ slopeBox, ∀ b : A, (∀ i, Commute (R i t x) b) → Commute (F x) b

namespace LocalRead

theorem component (R : ι → ℝ → X → A) (t : ℝ) (i : ι) :
    LocalRead R t (R i t) := fun _ _ _ h => h i

theorem one (R : ι → ℝ → X → A) (t : ℝ) :
    LocalRead R t (fun _ => 1) := fun _ _ b _ => Commute.one_left b

theorem add (hF : LocalRead R t F) (hH : LocalRead R t H) :
    LocalRead R t (fun x => F x + H x) :=
  fun x hx b h => (hF x hx b h).add_left (hH x hx b h)

theorem mul (hF : LocalRead R t F) (hH : LocalRead R t H) :
    LocalRead R t (fun x => F x * H x) :=
  fun x hx b h => (hF x hx b h).mul_left (hH x hx b h)

theorem smul {𝕜 : Type*} [SMul 𝕜 A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A]
    (hF : LocalRead R t F) (w : X → 𝕜) : LocalRead R t (fun x => w x • F x) :=
  fun x hx b h => (hF x hx b h).smul_left (w x)

theorem weighted [NormedAlgebra ℝ A] (R : ι → ℝ → X → A) (t : ℝ)
    (I : Finset ι) (w : ι → ℝ → X → ℝ) :
    LocalRead R t (weightedRead I R w t) :=
  fun x _ b h => Commute.sum_left I _ b fun i _ => (h i).smul_left (w i t x)

theorem limit {α : Type*} {l : Filter α} [l.NeBot] {U : α → X → A}
    (hU : ∀ᶠ a in l, LocalRead R t (U a))
    (hlim : ∀ x ∈ slopeBox, Tendsto (fun a => U a x) l (𝓝 (F x))) :
    LocalRead R t F :=
  fun x hx b h => commute_limit (hlim x hx) tendsto_const_nhds
    (hU.mono fun _ ha => ha x hx b h)

theorem commute (hF : LocalRead R t F) (hH : LocalRead R s H) {x y : X}
    (hx : x ∈ slopeBox) (hy : y ∈ slopeBox)
    (h : ∀ i j, Commute (R i t x) (R j s y)) : Commute (F x) (H y) :=
  hF x hx _ fun i => (hH y hy _ fun j => (h i j).symm).symm

end LocalRead

#print axioms LocalRead.weighted
#print axioms LocalRead.mul
#print axioms LocalRead.limit
#print axioms LocalRead.commute

end ADM.Slice
