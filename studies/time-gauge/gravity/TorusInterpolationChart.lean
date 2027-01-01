import TorusComplementChart
import TorusInterpolationFlat

/-! # Individual component estimates on the nonlinear atlas -/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

open TorusAtlas.Complementary
open TorusAtlas.Project (readout readout_rapid expansion_pair total_expansion)
open TensorForm (Index K K_pos K_ge_one)
open LatticeGauge (parts)
open TorusLapse (flatGauge JX)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000

open TorusAtlas (Atlas State Ball)
open LatticeChart (scalarEq vectorEq)
open LatticeGauge (normSq square)
open LatticeLift (sym_scale)
variable {s c : ℝ}

theorem dot_entry (X : Vec R) (j : I) : avg (X j * X j) ≤ avg (dot X X) := by
  rw [dot,map_sum]
  exact Finset.single_le_sum (f := fun i => avg (X i * X i))
    (fun i _ => by change 0 ≤ avg (X i * X i); rw [← pow_two]; exact square _) (Finset.mem_univ j)

theorem pair_entry (E : Tensor R) (i j : I) : avg (E i j * E i j) ≤ avg (pair E E) := by
  rw [pair,map_sum]
  exact (dot_entry (E i) j).trans
    (Finset.single_le_sum (f := fun a => avg (dot (E a) (E a)))
      (fun a _ => by
        change 0 ≤ avg (dot (E a) (E a))
        rw [dot,map_sum]
        exact Finset.sum_nonneg fun b _ => by change 0 ≤ avg (E a b * E a b); rw [← pow_two]; exact square _)
      (Finset.mem_univ i))

theorem gauge_component (f : R) (X : Vec R) (E : Tensor R) (hm : ∀ j, avg (X j) = 0)
    (h : LatticeAtlas.Free (flatGauge f X + E)) (j : I) :
    avg (f*f) ≤ avg (pair E E) ∧ avg (X j * X j) ≤ avg (pair E E) := by
  have ho := TorusLapse.cut_flat h f X
  have hn := normSq (flatGauge f X + E)
  rw [pair_add,map_add] at ho
  rw [add_pair,pair_add,pair_add,pair_comm E (flatGauge f X),map_add,map_add,map_add] at hn
  have hp := flat_strong f X hm
  have hj := dot_entry X j
  have hs : 0 ≤ avg (X j * X j) := by rw [←pow_two]; exact square _
  have hf : 0 ≤ avg (f*f) := by rw [←pow_two]; exact square _
  constructor <;> linarith only [ho,hn,hp,hj,hs,hf,normSq (JX X)]

private theorem raw_small {u : Atlas s c} {d : TorusAtlas.State} (hd : Ball s u.t d) :
    Small c d (Real.exp (-(2*d.1)) • u.K d) := by
  have hn : 0 ≤ 2*u.M :=
    (abs_nonneg _).trans ((u.regular.cost 0 0).eval (0:TorusAtlas.State) (0:Point))
  have h : ∀ x, TorusLapse.Cap x (0:Tensor R) (2*u.M) := by
    intro x i j
    simpa only [Pi.zero_apply,map_zero,abs_zero] using hn
  simpa only [add_zero] using atlas_cap hd h

theorem chart_component {u : Atlas s c} {d : TorusAtlas.State} (hd : Ball s u.t d) (i j : I) :
    let P := Real.exp (-(2*d.1)) • u.K d
    let S := scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) P
    let V := vectorEq (u.core d) P
    avg (u.Z d i j * u.Z d i j) ≤ 100 * (avg (S*S) + avg (dot V V)) := by
  intro P S V
  have hp : Sym P := sym_scale (u.freeK d).sym _
  have he : P-u.P d = -u.Z d := by rw [Atlas.P]; exact sub_add_cancel_left _ _
  have hc := chart_estimate hd hp ((reads_iff hd hp).mpr (he.symm ▸ (u.complement d).neg))
    (raw_small hd)
  have hj := pair_entry (P-u.P d) i j
  rw [he] at hj hc
  simp only [Pi.neg_apply] at hj
  rw [show -(u.Z d i j) * -(u.Z d i j) = u.Z d i j * u.Z d i j by ring] at hj
  change (103/400:ℝ)^2 * _ ≤ residualNormSq S V at hc
  have he' : 0 ≤ avg (u.Z d i j * u.Z d i j) := by rw [←pow_two]; exact square _
  rw [residualNormSq] at hc
  rw [←pow_two S]
  linarith only [hj,hc,he',potential_bound V,square S]

#print axioms gauge_component
#print axioms chart_component

end ADM.Quantum.TorusInterpolation
