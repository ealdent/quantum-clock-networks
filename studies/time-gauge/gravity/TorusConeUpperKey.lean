import TorusConeUpperKernel
import EinsteinConeSeries

/-! # Momentum conservation controls the multiplicity even for repeated sites -/
noncomputable section
namespace ADM.Quantum.TorusCone.Upper
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
open LatticeChart (Coord unitCoord Input Inside field field_scale)
open ScaleTT (WidthBound)
open HJ.TensorCubic.Window (pol_bound)
variable {S : Finset Site} {c s r : ℝ} {J : ℕ}

open ScaleTT (Mode Frame)
open Bargmann (weight weight_pos)

open HJ.TensorCubic.Shell (pairBound pair_sum)
open HJ.Flow.DeSitter.Torus (siteK siteK_pos)
variable {p : ℝ}

theorem arrange {μ : Block S J} (h : Pure μ.val) :
    ∃ i j k : Mode S, μ.val = wave ↑[i,j,k] ∧ rate i ≤ rate k ∧ rate j ≤ rate k := by
  obtain ⟨ν,hν,hc⟩ := h
  obtain ⟨i,j,k,rfl⟩ := Multiset.card_eq_three.mp hc
  change μ.val = wave ↑[i,j,k] at hν
  obtain hmax|hmax := le_total (max (rate i) (rate j)) (rate k)
  · exact ⟨i,j,k,hν,max_le_iff.mp hmax⟩
  obtain hij|hij := le_total (rate i) (rate j)
  · rw [max_eq_right hij] at hmax
    exact ⟨i,k,j,hν.trans (congrArg wave (Multiset.coe_eq_coe.mpr
      (List.Perm.cons _ (List.Perm.swap _ _ _)))),hij,hmax⟩
  · rw [max_eq_left hij] at hmax
    exact ⟨j,k,i,hν.trans (congrArg wave (Multiset.coe_eq_coe.mpr
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))),hij,hmax⟩

abbrev Key := ((Site × Site) × Fin 2) × Bool × Bool × Bool

def key (i j k : Mode S) : Key :=
  (((i.1.val,j.1.val),k.1.val.2),i.2,j.2,k.2)

private theorem balance {μ : Block S J} {i j k : Mode S} (h : μ.val = wave ↑[i,j,k]) (a : I) :
    ScaleTT.component a i + (ScaleTT.component a j + ScaleTT.component a k) = 0 := by
  have hx := ((neutral_mem μ.val).mp μ.property).2
  rw [h,wave,TorusQuantum.momentum_wave] at hx
  have hv := congrFun hx a
  change ScaleTT.momentum (i ::ₘ j ::ₘ k ::ₘ 0) a = 0 at hv
  simpa only [ScaleTT.momentum_cons,ScaleTT.momentum_zero,Pi.zero_apply,add_zero] using hv

/-- The omitted vector is determined by the two retained circular waves.
Its polarization and sign are recorded separately. -/
theorem recover_key {μ ν : Block S J} {i j k a d f : Mode S}
    (hμ : μ.val = wave ↑[i,j,k]) (hν : ν.val = wave ↑[a,d,f])
    (he : key i j k = key a d f) : μ = ν := by
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨⟨⟨hi,hj⟩,hpol⟩,hi',hj',hs⟩ := he
  have ei : i = a := Prod.ext (Subtype.ext hi) hi'
  have ej : j = d := Prod.ext (Subtype.ext hj) hj'
  subst a d
  have hfreq : k.1.val.1.val = f.1.val.1.val := by
    funext l
    have eq := (balance hμ l).trans (balance hν l).symm
    have eq' := add_left_cancel (add_left_cancel eq)
    simp only [ScaleTT.component,hs] at eq'
    split at eq' <;> exact_mod_cast (by simpa using eq' :
      (k.1.val.1.val l : ℝ) = (f.1.val.1.val l : ℝ))
  have ek : k = f := Prod.ext (Subtype.ext (Prod.ext (Subtype.ext hfreq) hpol)) hs
  subst f
  exact Subtype.ext (hμ.trans hν.symm)

def kernel (w : ℝ) (x : Key) := pairBound w x.1

theorem kernel_pos (w : ℝ) (x : Key) : 0 < kernel w x :=
  mul_pos (Real.rpow_pos_of_pos (siteK_pos _) _) (Real.rpow_pos_of_pos (siteK_pos _) _)

theorem kernel_sum {w : ℝ} (hw : 3 < w) : Summable (kernel w) := by
  have h : 0 ≤ pairBound w := fun y => (kernel_pos w (y,true,true,true)).le
  simpa only [kernel,mul_one] using (HJ.TensorCubic.Shell.pair_sum hw).mul_of_nonneg
    (hasSum_fintype (fun _ : Bool × Bool × Bool => (1:ℝ))).summable h (fun _ => zero_le_one)

#print axioms arrange
#print axioms recover_key
#print axioms kernel_sum

end ADM.Quantum.TorusCone.Upper
