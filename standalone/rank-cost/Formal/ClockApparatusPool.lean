import Formal.ClockApparatusBlocks
import Formal.ClockApparatusResponse

/-!
Purify a finite mixture with its classical label.
Center the reference Hamiltonian separately in each
block so that classical variations of the energy mean
do not contribute to the variance used in the bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

open Selection Offset Witness
variable (r : Reference Y)
def origin := Offset.shift r.law 1 r.center

theorem origin_action (u : Y → ℂ) : origin r u = miss r.law r.center u := by
  rw [origin,Offset.shift,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    Complex.ofReal_one,one_smul,LinearMap.id_apply,Witness.miss]

theorem origin_herm : SymmetricOp (origin r) := by
  intro u v
  rw [origin_action,origin_action,Witness.miss,Witness.miss,dot_sub_l,dot_sub_r,dot_scale_l,
    dot_scale_r,Complex.conj_ofReal,r.herm]

theorem scaled_mean (H : Operator Y) (z : ℂ) (u : Y → ℂ) :
    mean H (z • u) = Complex.normSq z * mean H u := by
  rw [mean,map_smul,dot_scale_l,dot_scale_r,← mul_assoc,← Complex.normSq_eq_conj_mul_self,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mean]

variable (f : I → Reference Y) (w : I → ℂ) (h : weight w = 1)
def flagged (z : I × Y) := w z.1 * (f z.1).state z.2
def pooled : Reference (I × Y) where
  law := byLabel (Equiv.refl _) (fun i => origin (f i))
  herm := byLabel_herm _ _ (fun i => origin_herm (f i))
  state := flagged f w
  normalized := by
    rw [split_weight (Equiv.refl _)]
    refine Eq.trans (b:=weight w) ?_ h
    refine sum_congr rfl fun i _ => ?_
    change weight (w i • (f i).state) = _
    rw [smul_mass,(f i).normalized,mul_one]

theorem pool_center : (pooled f w h).center = 0 := by
  rw [Reference.center]
  change mean (byLabel (Equiv.refl _) _) _ = _
  rw [split_mean]
  refine sum_eq_zero fun i _ => ?_
  change mean (origin (f i)) (w i • (f i).state) = _
  rw [scaled_mean,mean,origin_action,(f i).centered,Complex.zero_re,mul_zero]

theorem pool_variance :
    (pooled f w h).variance = ∑ i, Complex.normSq (w i)*(f i).variance := by
  rw [Reference.variance,Witness.error,Witness.miss,pool_center,Complex.ofReal_zero,
    zero_smul,sub_zero,split_weight (Equiv.refl _)]
  refine sum_congr rfl fun i _ => ?_
  change weight (slice (Equiv.refl _) (byLabel _ _ (flagged f w)) i) = _
  rw [inside]
  change weight (origin (f i) (w i • (f i).state)) = _
  rw [map_smul,smul_mass,origin_action]
  rfl

end ClockNetwork.Apparatus
