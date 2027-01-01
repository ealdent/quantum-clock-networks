import TorusGravitonMeter
import TorusGravitonLevel
import TorusGravitonJoint

/-! # Locality with respect to the physical pair matrix units

A support bound means that the observable commutes with all matched-pair
matrix units on spectator sites. Full tensor support implies this property.
The converse is not required. Both classes allow unrestricted shear operators.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


def Supported (S : Finset Site) (A : End) : Prop :=
  ∀ i ∉ S, ∀ k l, Commute (restricted i k l) A

def Local (A : End) : Prop := ∃ S, Supported S A

def QuasiLocal (A : End) : Prop := A ∈ closure {B : End | Local B}

theorem adj_comm (h : Commute A B) : Commute A.adjoint B.adjoint := by
  have he := congrArg ContinuousLinearMap.adjoint h.eq
  change (A.comp B).adjoint = (B.comp A).adjoint at he
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp] at he
  exact he.symm

theorem scale_comm (h : Commute A B) (z : ℂ) : Commute (z • A) B := by
  show (z • A) * B = B * (z • A)
  rw [Joint.csmul_mul,Joint.mul_csmul,h.eq]

theorem Supported.mono (h : Supported S A) (hst : S ⊆ T) : Supported T A :=
  fun i hi => h i (fun hs => hi (hst hs))

theorem Supported.zero (S : Finset Site) : Supported S 0 :=
  fun _ _ _ _ => Commute.zero_right _

theorem Supported.one (S : Finset Site) : Supported S 1 :=
  fun _ _ _ _ => Commute.one_right _

theorem Supported.add (ha : Supported S A) (hb : Supported S B) : Supported S (A+B) :=
  fun i hi k l => (ha i hi k l).add_right (hb i hi k l)

theorem Supported.sub (ha : Supported S A) (hb : Supported S B) : Supported S (A-B) :=
  fun i hi k l => (ha i hi k l).sub_right (hb i hi k l)

theorem Supported.mul (ha : Supported S A) (hb : Supported S B) : Supported S (A*B) :=
  fun i hi k l => (ha i hi k l).mul_right (hb i hi k l)

theorem Supported.smul (ha : Supported S A) (z : ℂ) : Supported S (z • A) :=
  fun i hi k l => (scale_comm (ha i hi k l).symm z).symm

theorem Supported.adjoint (ha : Supported S A) : Supported S A.adjoint := by
  intro i hi k l
  simpa only [restricted_adjoint] using adj_comm (ha i hi l k)

theorem Supported.sum {ι : Type} (u : Finset ι) (F : ι → End)
    (hf : ∀ i ∈ u, Supported S (F i)) : Supported S (∑ i ∈ u, F i) :=
  fun i hi k l => Commute.sum_right u F _ fun j hj => hf j hj i hi k l

theorem Supported.prod (u : List End) (h : ∀ B ∈ u, Supported S B) :
    Supported S u.prod := by
  induction u with
  | nil => exact Supported.one S
  | cons A u ih =>
    rw [List.prod_cons]
    exact (h A List.mem_cons_self).mul (ih fun B hb => h B (List.mem_cons_of_mem _ hb))

theorem supported_restricted (hi : i ∈ S) (k l : ℕ) : Supported S (restricted i k l) :=
  fun j hj a b => restricted_commute (show j ≠ i from fun he => hj (he.symm ▸ hi)) a b k l

theorem Supported.local (h : Supported S A) : Local A := ⟨S,h⟩

theorem Local.one : Local 1 := (Supported.one ∅).local

theorem Local.add (ha : Local A) (hb : Local B) : Local (A+B) := by
  obtain ⟨S,h⟩ := ha
  obtain ⟨T,g⟩ := hb
  exact ((h.mono (Finset.subset_union_left (s₂:=T))).add
    (g.mono Finset.subset_union_right)).local

theorem Local.mul (ha : Local A) (hb : Local B) : Local (A*B) := by
  obtain ⟨S,h⟩ := ha
  obtain ⟨T,g⟩ := hb
  exact ((h.mono (Finset.subset_union_left (s₂:=T))).mul
    (g.mono Finset.subset_union_right)).local

theorem Local.smul (ha : Local A) (z : ℂ) : Local (z • A) := by
  obtain ⟨_,h⟩ := ha
  exact (h.smul z).local

theorem Local.adjoint (ha : Local A) : Local A.adjoint := by
  obtain ⟨_,h⟩ := ha
  exact h.adjoint.local

theorem Local.quasi (ha : Local A) : QuasiLocal A :=
  subset_closure (s:={B : End | Local B}) ha

theorem QuasiLocal.approx (ha : QuasiLocal A) {ε : ℝ} (he : 0 < ε) :
    ∃ B, Local B ∧ ‖A-B‖ < ε := by
  simpa only [dist_eq_norm_sub,Set.mem_setOf_eq] using
    ((Metric.mem_closure_iff (α:=End) (s:={B : End | Local B}) (a:=A)).mp ha ε he)

private theorem closure_bin (f : End → End → End)
    (h : ∀ {A B}, Local A → Local B → Local (f A B))
    (hl : ∀ B, Continuous (fun A => f A B)) (hr : ∀ A, Continuous (f A))
    (ha : QuasiLocal A) (hb : QuasiLocal B) : QuasiLocal (f A B) := by
  have hx : f A B ∈ closure (closure {D : End | Local D}) :=
    map_mem_closure (f:=fun C => f C B) (s:={u | Local u}) (hl B) ha fun C hc =>
      map_mem_closure (f:=f C) (s:={u | Local u}) (hr C) hb fun _ hd => h hc hd
  rw [closure_closure] at hx
  exact hx

theorem QuasiLocal.mul (ha : QuasiLocal A) (hb : QuasiLocal B) : QuasiLocal (A*B) :=
  closure_bin (· * ·) Local.mul
    (fun D => ((ContinuousLinearMap.compL ℂ Hilbert Hilbert Hilbert).flip D).continuous)
    (fun C => (ContinuousLinearMap.compL ℂ Hilbert Hilbert Hilbert C).continuous) ha hb

theorem QuasiLocal.add (ha : QuasiLocal A) (hb : QuasiLocal B) : QuasiLocal (A+B) :=
  closure_bin (· + ·) Local.add (fun _ => continuous_id.add continuous_const)
    (fun _ => continuous_const.add continuous_id) ha hb

theorem QuasiLocal.smul (ha : QuasiLocal A) (z : ℂ) : QuasiLocal (z • A) :=
  map_mem_closure (continuous_const.smul continuous_id : Continuous (fun B : End => z • B))
    ha (fun _ h => Local.smul h z)

theorem QuasiLocal.adjoint (ha : QuasiLocal A) : QuasiLocal A.adjoint :=
  map_mem_closure ContinuousLinearMap.adjoint.continuous ha (fun _ h => Local.adjoint h)

#print axioms Supported.prod
#print axioms supported_restricted
#print axioms QuasiLocal.mul
#print axioms QuasiLocal.adjoint

end ADM.Quantum.Osgood.Pair.Central
