import TorusGravitonTime
import TorusGravitonWedge

/-! # An independent phase observation in a growing three-dimensional set of modes -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

variable {n : ℕ} {j : Site}

def amplifier (n : ℕ) : ℝ := 4 * (n:ℝ)^5

def factor (n : ℕ) (i : Site) : ℂ :=
  -Complex.I * ((siteFreq i / amplifier n : ℝ):ℂ)

def rotated (n : ℕ) (i : Site) : End := factor n i • down i n

def phaseMeter (n : ℕ) : End :=
  quadrature (collective (wedge n) (rotated n))

theorem amp_pos (hn : 0 < n) : 0 < amplifier n := by
  unfold amplifier; positivity

theorem factor_norm (hi : i ∈ wedge n) : ‖factor n i‖ ≤ 1 := by
  rw [factor,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (siteFreq_pos i).le (by unfold amplifier; positivity))]
  exact div_le_one_of_le₀ (wedge_freq hi).2 (by unfold amplifier; positivity)

theorem rotated_norm (hi : i ∈ wedge n) : ‖rotated n i‖ ≤ 1 := by
  refine (rotated n i).opNorm_le_bound zero_le_one fun x => ?_
  rw [rotated,ContinuousLinearMap.smul_apply,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (factor_norm hi)).trans
    ((down i n).le_of_opNorm_le (down_norm i n) x)

theorem phaseMeter_sa (n : ℕ) : IsSelfAdjoint (phaseMeter n) := quadrature_sa _

theorem phaseMeter_norm (n : ℕ) : ‖phaseMeter n‖ ≤ 1 :=
  quadrature_norm (collective_norm _ _ fun _ hi => rotated_norm hi)

private theorem commute_scale {D E : End} (h : Commute D E) (z y : ℂ) :
    Commute (z • D) (y • E) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have he : D (E x) = E (D x) := DFunLike.congr_fun h.eq x
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,he]
  rw [smul_comm]

theorem rotated_commute (hne : i ≠ j) (n : ℕ) :
    Commute (rotated n i) (rotated n j).adjoint := by
  rw [rotated,rotated,map_smulₛₗ]
  exact commute_scale (down_commute hne n n) _ _


private theorem commute_total {P Q : Site → End} {F G : Finset Site}
    (h : ∀ i ∈ F, ∀ j ∈ G, Commute (P i) (Q j)) :
    Commute (∑ i ∈ F, P i) (∑ j ∈ G, Q j) := by
  unfold Commute SemiconjBy
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => (h i hi j hj).eq

private theorem commute_adjoints {D E : End} (h : Commute D E) :
    Commute D.adjoint E.adjoint := by
  change D.adjoint * E.adjoint = E.adjoint * D.adjoint
  have ht := congrArg ContinuousLinearMap.adjoint h.eq
  change (D.comp E).adjoint = (E.comp D).adjoint at ht
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp] at ht
  exact ht.symm

private theorem commute_left {D E : End} (h : Commute D E) (y : ℂ) :
    Commute D (y • E) := by
  simpa only [one_smul] using commute_scale h 1 y

private theorem commute_both {D E : End} (h : Commute D E) (h' : Commute D E.adjoint) :
    Commute (quadrature D) (quadrature E) := by
  have hb := commute_adjoints h'
  rw [ContinuousLinearMap.adjoint_adjoint] at hb
  exact commute_scale ((h.add_right h').add_left (hb.add_right (commute_adjoints h))) _ _

theorem meters_commute (l n : ℕ) : Commute (reader l) (phaseMeter n) := by
  have hoff (i : Site) (hi : i ∈ band l) (j : Site) (hj : j ∈ wedge n) : i ≠ j := by
    rintro rfl
    exact (wedge_off_axis hj).ne (band_freq hi).2.2.symm
  apply commute_both
  · exact commute_scale (commute_total (P:=fun i => down i l) (Q:=rotated n)
      (F:=band l) (G:=wedge n) fun i hi j hj =>
        commute_left (down_pairwise (hoff i hi j hj) l n) (factor n j)) _ _
  · rw [collective,collective,map_smulₛₗ,map_sum]
    apply commute_scale
    apply commute_total
    intro i hi j hj
    rw [rotated,map_smulₛₗ]
    exact commute_left (down_commute (hoff i hi j hj) l n) _

#print axioms meters_commute
#print axioms amp_pos
#print axioms factor_norm
#print axioms rotated_norm
#print axioms phaseMeter_sa
#print axioms phaseMeter_norm
#print axioms rotated_commute

end ADM.Quantum.Osgood.Pair
