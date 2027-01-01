import TorusQuadraticLaunchBand
import TorusQuadraticLaunchRadial
/-! Exact regrouping and uniform energy estimate on an arbitrary finite band. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open Real (exp)
open LatticeCharge (Site idx)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TensorForm (Index K K_pos K_ge_one)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff keep keep_apply)
open TorusAtlas.Clip (Window domain data rawQ rawP sqLength)
open AntiWick.Infinite (embed)
open AntiWick.Infinite.Packet (Labels)
open Noise (phasePoint)
variable {a s c L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}

private theorem kept_modes (S : Finset Site) (x : Coord) (g : Site → ℝ) :
    (∑' j, (g (site j) * coefficient (keep S x.2) j)^2) =
    ∑ i : ↥S, g i.val ^ 2 * bandSquare x (.inr i.val) := by
  classical
  let f : ↥S × Fin 2 → Index := fun j => idx j.1.val j.2
  have hf : Function.Injective f := by
    intro y z h
    obtain ⟨h₁,h₂⟩ := (LatticeCharge.index_eq _ _ _ _).mp h
    exact Prod.ext (Subtype.ext h₁) h₂
  rw [tsum_eq_sum (s := Finset.univ.image f),Finset.sum_image hf.injOn,
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi (k : Fin 2) : site (idx i.val k) = i.val := rfl
    simp only [Fin.sum_univ_two,f,coefficient,keep_apply,hi,if_pos i.property,
      bandSquare,bandRead,mul_pow,mul_add]
  intro j hj
  have hn : site j ∉ S := fun h => hj (Finset.mem_image.mpr
    ⟨(⟨site j,h⟩,j.2.2),Finset.mem_univ _,rfl⟩)
  simp [coefficient,keep_apply,hn]

private theorem kept_mass (S : Finset Site) (x : Coord) :
    (∑' j, coefficient (keep S x.2) j ^ 2) =
      ∑ i : ↥S, bandSquare x (.inr i.val) := by
  simpa only [one_mul,one_pow] using kept_modes S x (fun _ => 1)

theorem launch_cut_energy (S : Finset Site) (d : ChartState) :
    vacuumEnergy (weaken (cutoff S d)) =
    (∑ g, ((d.2.1.1 g)^2 + inertia d.1 * (d.2.2.1 g)^2)) +
    ∑ i : ↥S, ((1 + siteFreq i.val ^ 2) * bandSquare d.2.1 (.inr i.val) +
        inertia d.1 * bandSquare d.2.2 (.inr i.val)) := by
  have hk : (∑' j, (K j * coefficient (keep S d.2.1.2) j)^2) =
      ∑ i : ↥S, siteFreq i.val ^ 2 * bandSquare d.2.1 (.inr i.val) :=
    kept_modes S d.2.1 siteFreq
  simp only [TorusAtlas.cutoff_apply,vacuumEnergy_eval,physicalMass_apply,stiffness_value,
    kept_mass S d.2.1,kept_mass S d.2.2,hk,add_mul,one_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

def launchPrice (s : ℝ) (ρ : TorusQuantum.Width) :=
  shearPrice s ρ + 8 / exp (2*s)

theorem launchPrice_pos (s : ℝ) (ρ : TorusQuantum.Width) : 0 < launchPrice s ρ :=
  add_pos_of_nonneg_of_pos (shearPrice_nn s ρ) (by positivity)

theorem launch_cut (hm : Pair.Matched s β) (ρ : TorusQuantum.Width) (w : Window u a)
    {S : Finset Site} (hL : 1 ≤ L) (hS : ∀ i ∈ S, siteFreq i ≤ L) (z : Labels) :
    vacuumEnergy (weaken (cutoff S (phasePoint β ρ w 0 z))) ≤
      launchPrice s ρ * β.hbar * L * launchRadius (embed S) z := by
  let d := phasePoint β ρ w 0 z
  have hs : d.1 = s := add_zero _
  have hh := β.hbar_pos
  have hc := launchPrice_pos s ρ
  rw [launch_cut_energy,launchRadius,Fintype.sum_sum_type,Fintype.sum_prod_type,mul_add]
  simp only [Fintype.sum_bool]
  rw [Finset.mul_sum,Finset.mul_sum]
  change (∑ g, (d.2.1.1 g ^ 2 + inertia d.1 * d.2.2.1 g ^ 2)) +
    (∑ i : ↥S, ((1 + siteFreq i.val ^ 2) * bandSquare d.2.1 (.inr i.val) +
      inertia d.1 * bandSquare d.2.2 (.inr i.val))) ≤ _
  rw [hs]
  apply add_le_add
  · refine Finset.sum_le_sum fun g _ => (launch_shear β ρ w g z).trans ?_
    change _ ≤ _ * ‖z (.inl g)‖^2
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity :
      0 ≤ 8 / exp (2*s))) hh.le).trans
        (le_mul_of_one_le_right (mul_nonneg hc.le hh.le) hL)
  · refine Finset.sum_le_sum fun i _ => (launch_band hm ρ w i.val z).trans ?_
    change _ ≤ _ * (‖z (.inr (i.val,true))‖^2 + ‖z (.inr (i.val,false))‖^2)
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (shearPrice_nn s ρ)) hh.le) (hS i.val i.property)
      (siteFreq_pos i.val).le (mul_nonneg hc.le hh.le)

#print axioms launch_cut_energy
#print axioms launch_cut

end ADM.Quantum.Osgood.Quadratic
