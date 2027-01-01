import GraphKinematicsContact
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Identification with actual unbounded positions

Dense range for the single weight 1+|p|² is enough. There is no
hypothesis that the output of the Hamiltonian is another test.
-/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Positions
variable (s : Positions D E)

def Total (p : D) : Prop :=
  DenseRange (fun a : D => s.J ((1+star p*p)*a))

theorem graph {p : D} {x y : E} (hd : s.Total p) (h : s.Product p x y) :
    (x,y) ∈ closure (Set.range (fun a : D => (s.J a,s.J (p*a)))) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a,ha⟩ := DenseRange.exists_dist_lt hd x (half_pos hε)
  obtain ⟨b,hb⟩ := DenseRange.exists_dist_lt hd y (half_pos hε)
  let c := a+star p*b
  let d := b-p*a
  have hc := s.product_eval p c d
  have hu : ⟪x-s.J c,s.J (star p*d)⟫_ℂ = ⟪y-s.J (p*c),s.J d⟫_ℂ := by
    rw [inner_sub_left,inner_sub_left,h d,hc]
  rw [dist_eq_norm,show s.J ((1+star p*p)*a) = s.J c-s.J (star p*d) by
    rw [←map_sub]; congr 1; unfold c d; ring,sub_sub_eq_add_sub,add_sub_right_comm] at ha
  rw [dist_eq_norm,show s.J ((1+star p*p)*b) = s.J (p*c)+s.J d by
    rw [←map_add]; congr 1; unfold c d; ring,←sub_sub] at hb
  have ha' := pow_lt_pow_left₀ ha (norm_nonneg _) (by decide : 2 ≠ 0)
  have hb' := pow_lt_pow_left₀ hb (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [norm_add_sq (𝕜:=ℂ),hu] at ha'
  rw [norm_sub_sq (𝕜:=ℂ)] at hb'
  refine ⟨_,⟨c,rfl⟩,?_⟩
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
  constructor <;> apply lt_of_pow_lt_pow_left₀ 2 hε.le <;>
    linarith only [ha',hb',sq_nonneg ‖s.J (star p*d)‖,sq_nonneg ‖s.J d‖,
      sq_nonneg ‖x-s.J c‖,sq_nonneg ‖y-s.J (p*c)‖,sq_nonneg ε]

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Under multiplication by the test functions, the abstract product is
the maximal multiplication operator on L², a.e. on configuration space. -/
theorem pointwise (s : Positions D (Lp ℂ 2 μ))
    {p : D} {f : Ω → ℂ} (hm : ∀ b : D, ∀ᵐ z ∂μ, s.J (p*b) z = f z*s.J b z)
    {x y : Lp ℂ 2 μ} (hd : s.Total p) (h : s.Product p x y) :
    ∀ᵐ z ∂μ, y z = f z*x z := by
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (s.graph hd h)
  choose a ha using hw
  have hx : Tendsto (fun n => s.J (a n)) atTop (𝓝 x) := by
    simpa only [←ha] using hw'.fst_nhds
  have hy : Tendsto (fun n => s.J (p*a n)) atTop (𝓝 y) := by
    simpa only [←ha] using hw'.snd_nhds
  obtain ⟨t,ht,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae'
  obtain ⟨u,hu,hlim'⟩ := (tendstoInMeasure_of_tendsto_Lp (hy.comp ht)).exists_seq_tendsto_ae'
  filter_upwards [hlim,hlim',ae_all_iff.mpr fun n => hm (a (t (u n)))] with z h₁ h₂ h₃
  exact tendsto_nhds_unique h₂ ((tendsto_const_nhds (x:=f z)).mul (h₁.comp hu) |>.congr'
      (Eventually.of_forall fun n => (h₃ n).symm))

end Positions
#print axioms Positions.graph
#print axioms Positions.pointwise
end ADM.GraphKinematics
