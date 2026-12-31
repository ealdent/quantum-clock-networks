import TorusQuadraticBridgeFlow
/-! Separating the selected wave pairs from the five shears and the remaining pairs. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Real (exp)
open LatticeCharge (Site idx)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff keep keep_apply)
open TorusAtlas.Clip (Window domain data rawQ rawP sqLength)
open AntiWick.Infinite.Packet (Labels)
open Noise (phasePoint)
variable {a s c : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) {A S : Finset Site}

def shearScore (l : ℝ) (d : ChartState) :=
  ∑ g, (l * d.2.1.1 g ^ 2 + inertia d.1 * d.2.2.1 g ^ 2)

def pairScore (l : ℝ) (d : ChartState) (i : Site) :=
  (siteFreq i ^ 2 + l) * bandSquare d.2.1 (.inr i) + inertia d.1 * bandSquare d.2.2 (.inr i)

private theorem kept_sum (S : Finset Site) (x : Coord) (g : Site → ℝ) :
    (∑' j, (g (site j) * coefficient (keep S x.2) j)^2) =
    ∑ i ∈ S, g i ^ 2 * bandSquare x (.inr i) := by
  classical
  let f : Site × Fin 2 → Index := fun j => idx j.1 j.2
  have hf : Function.Injective f := by
    intro y z h
    obtain ⟨h₁,h₂⟩ := (LatticeCharge.index_eq _ _ _ _).mp h
    exact Prod.ext h₁ h₂
  rw [tsum_eq_sum (s := (S ×ˢ Finset.univ).image f),Finset.sum_image hf.injOn,
    Finset.sum_product]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have he (k : Fin 2) : site (idx i k) = i := rfl
    simp only [Fin.sum_univ_two,f,coefficient,keep_apply,he,if_pos hi,
      bandSquare,bandRead,mul_pow,mul_add]
  intro j hj
  have hn : site j ∉ S := fun h => hj (Finset.mem_image.mpr
    ⟨(site j,j.2.2),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩)
  simp [coefficient,keep_apply,hn]

theorem quad_truncated (S : Finset Site) (l : ℝ) (d : ChartState) :
    quad l (weaken (cutoff S d)) = shearScore l d + ∑ i ∈ S, pairScore l d i := by
  have hm (x : Coord) : (∑' j, coefficient (keep S x.2) j ^ 2) =
      ∑ i ∈ S, bandSquare x (.inr i) := by
    simpa only [one_mul,one_pow] using kept_sum S x (fun _ => 1)
  have hk : (∑' j, (K j * coefficient (keep S d.2.1.2) j)^2) =
      ∑ i ∈ S, siteFreq i ^ 2 * bandSquare d.2.1 (.inr i) :=
    kept_sum S d.2.1 siteFreq
  simp only [TorusAtlas.cutoff_apply,quad_eval,physicalMass_apply,stiffness_value,
    hm d.2.1,hm d.2.2,hk,shearScore,pairScore,add_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- The active term contains only the selected wave pairs, with no shear cost. -/
def active (A : Finset Site) (l t : ℝ) : Detector where
  toProbe := Noise.minus (driver β ρ w A l t).toProbe (driver β ρ w ∅ l t).toProbe
  invariant j τ z := congrArg₂ (· - ·)
    ((driver β ρ w A l t).invariant j τ z) ((driver β ρ w ∅ l t).invariant j τ z)

theorem active_op (A : Finset Site) (l t : ℝ) :
    (active β ρ w A l t).op = (driver β ρ w A l t).op - (driver β ρ w ∅ l t).op :=
  Noise.sub_op (fun _ => rfl)

theorem active_act (A : Finset Site) (l t : ℝ) :
    (active β ρ w A l t).act = (driver β ρ w A l t).act - (driver β ρ w ∅ l t).act := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun U : Space →L[ℂ] Space => U x.val) (active_op β ρ w A l t)

theorem active_value (A : Finset Site) (l t : ℝ) (z : Labels) :
    (active β ρ w A l t).value z =
      (-exp (s+t)/c) * ∑ i ∈ A, pairScore l (phasePoint β ρ w t z) i := by
  change (driver β ρ w A l t).value z - (driver β ρ w ∅ l t).value z = _
  rw [driver_value,driver_value,quad_truncated,quad_truncated,Finset.sum_empty]
  ring

theorem active_regular (A : Finset Site) (l : ℝ) : TimeContinuous (active β ρ w A l) := by
  intro t ε hε
  filter_upwards [driver_regular β ρ w A l t _ (half_pos hε),
    driver_regular β ρ w ∅ l t _ (half_pos hε)] with r hr hs z
  change |((driver β ρ w A l r).value z - (driver β ρ w ∅ l r).value z) -
    ((driver β ρ w A l t).value z - (driver β ρ w ∅ l t).value z)| < ε
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add (hr z) (hs z)).trans_eq (add_halves _))

theorem driver_split_value (l t : ℝ) (h : A ⊆ S) (z : Labels) :
    (driver β ρ w S l t).value z =
      (driver β ρ w (S \ A) l t).value z + (active β ρ w A l t).value z := by
  rw [driver_value,driver_value,quad_truncated,quad_truncated,active_value,
    ← mul_add,add_assoc,Finset.sum_sdiff h]

theorem driver_split (l t : ℝ) (h : A ⊆ S) :
    (driver β ρ w S l t).op =
      (driver β ρ w (S \ A) l t).op + (active β ρ w A l t).op := by
  have he : (active β ρ w A l t).op =
      (driver β ρ w S l t).op - (driver β ρ w (S \ A) l t).op := by
    apply Noise.sub_op
    intro z
    rw [driver_split_value β ρ w l t h,add_sub_cancel_left]
  rw [he,add_sub_cancel]

theorem driver_split_act (l t : ℝ) (h : A ⊆ S) :
    (driver β ρ w S l t).act =
      (driver β ρ w (S \ A) l t).act + (active β ρ w A l t).act := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun U : Space →L[ℂ] Space => U x.val) (driver_split β ρ w l t h)

#print axioms quad_truncated
#print axioms active_value
#print axioms active_regular
#print axioms driver_split
#print axioms driver_split_act

end ADM.Quantum.Osgood.Quadratic
