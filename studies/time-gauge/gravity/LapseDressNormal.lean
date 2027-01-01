import LapseDressDensity

/-! # A dressed normal requires no additional moment of the metric law -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {B : L} {w : ℝ} (f : Law B w)
open MovingGauge.Horizontal.Kinetic
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {T : Ω → R} {l m : R} (P : Patch l m)

open Dual.Split
open One
open LocalHessian (Lattice)
variable {e : R} {r : ℝ} {k : Lattice} {q : Cap.Ensemble Ω}

variable (q)

def evalAt (p : R) (z : Ω) := region.calculus.value (q.metricAt z) (test f p)
def contactAt (x : Torus.State μ F) (l p : R) (κ : ℝ) (z : Ω) :=
  let t := q.metricAt z
  κ * (-2 * avg (Symbol.contract (grad f t p)
    (Symbol.A (g t) (l*region.read t B) (grad f t p)))) * ρ x z

def Reads (u : Study R (Torus.State μ F)) :=
  ∀ p x, ∀ᵐ z ∂μ, (u.F p x) z = (evalAt f q p z : ℂ) • x z

def Powers (u : Study R (Torus.State μ F)) (l : R) (κ : ℝ) :=
  ∀ p, (∀ y, |eval y p| ≤ 1) →
    Nonempty (One.Form u l p (evalAt f q p) (contactAt f q u.ψ.val l p κ))

omit [InnerProductSpace ℂ F] in
theorem trace (x : Torus.State μ F) (l p : R) (κ : ℝ) : contactAt f q x l p κ =
    charge x (fun z => gamma f (q.metricAt z)) l (κ * (1+w)^2) p := by
  funext z
  dsimp only [contactAt]
  rw [kinetic,charge,mass]
  ring

theorem finite (hm : Sees q B) (x : Torus.State μ F) (l p : R) (κ : ℝ) :
    Integrable (contactAt f q x l p κ) μ := by
  rw [trace,charge_exact f q hm]
  exact One.contact_int _ _ _ _ _

theorem adapted [CompleteSpace F] (hm : Sees q B) (hw : 1+w ≠ 0)
    (h : Reads f q u) (hs : One.Sym u l) (hx : u.ψ.val ≠ 0)
    (hk : κ ≠ 0) (ht : Powers f q u l κ) : l = 0 := by
  have hh (p) : evalAt f q p = fun z => One.field (effective f q hm) z p :=
    funext fun z => (cap_value f q hm z p).symm
  have hn : One.Normal u (effective f q hm) l :=
    ⟨fun p x => by simpa only [hh] using h p x,hs⟩
  have hr : Tables u (effective f q hm) (fun z => gamma f (q.metricAt z)) l (κ*(1+w)^2) := by
    intro p hp
    refine ⟨?_,?_⟩
    · rw [← trace]; exact finite _ _ hm _ _ _ _
    · simpa only [hh,trace] using ht p hp
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra hl
  obtain ⟨e,r,he,hx'⟩ := One.locate hl
  exact hx (no_vector hn.readout hs hr (mul_ne_zero hk (pow_ne_zero _ hw))
    (fun z => positive f (q.metricAt z)) he (hx'.trans_ne one_ne_zero)
    (fun z => smooth f q hm z e) (one_ne_zero : (1:Lattice) ≠ 0))

theorem weight_five [CompleteSpace F] (h : Reads (vol.pow 5) q u)
    (hs : One.Sym u l) (hx : u.ψ.val ≠ 0) (hk : κ ≠ 0)
    (ht : Powers (vol.pow 5) q u l κ) : l = 0 :=
  adapted _ q (weight_power q 5) (by norm_num) h hs hx hk ht

#print axioms trace
#print axioms finite
#print axioms adapted
#print axioms weight_five

end ADM.LapseShell.Dressing
