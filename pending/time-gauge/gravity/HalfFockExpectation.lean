import HalfFockFinite
import HalfFockInduction

/-! # Stabilization and a unique Gaussian expectation
Every test has a finite set of directions sufficient to determine its
integral in every larger cylinder. The integration-by-parts rule also
uniquely characterizes the resulting complex-linear functional.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

def Stable (p : P) (z : ℂ) : Prop :=
  ∃ s : Finset R, ∀ a : Cylinder, (∀ f ∈ s, f ∈ a.V) → a.E p = z

namespace Stable
variable {p q : P} {z w : ℂ}

theorem lit (z : ℂ) : Stable (HalfFock.lit z) z := by
  refine ⟨∅,fun a _ => ?_⟩
  rw [show HalfFock.lit z = z • (1 : P) from (mul_one _).symm.trans (lit_mul z 1),
    map_smul,a.mass,smul_eq_mul,mul_one]

theorem jointly (hp : Stable p z) (hq : Stable q w) :
    ∃ a : Cylinder, a.E p = z ∧ a.E q = w := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  obtain ⟨a,ha⟩ := Cylinder.covers (s ∪ t)
  exact ⟨a,hs a (fun _ h => ha _ (Finset.mem_union_left t h)),
    ht a (fun _ h => ha _ (Finset.mem_union_right s h))⟩

theorem unique (hp : Stable p z) (hq : Stable p w) : z = w := by
  obtain ⟨_,he,hk⟩ := hp.jointly hq
  exact he.symm.trans hk

theorem add (hp : Stable p z) (hq : Stable q w) : Stable (p+q) (z+w) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  refine ⟨s ∪ t,fun a ha => ?_⟩
  rw [map_add,hs a (fun _ h => ha _ (Finset.mem_union_left t h)),
    ht a (fun _ h => ha _ (Finset.mem_union_right s h))]

theorem scale (hp : Stable p z) (c : ℂ) : Stable (c • p) (c*z) := by
  obtain ⟨s,hs⟩ := hp
  exact ⟨s,fun a ha => by rw [map_smul,hs a ha,smul_eq_mul]⟩

theorem adjoint (hp : Stable p z) : Stable (adj p) (conj z) := by
  obtain ⟨s,hs⟩ := hp
  exact ⟨s,fun a ha => by rw [a.herm,hs a ha]⟩

theorem step (f : R) (hp : Stable (d f p) z) : Stable (field f*p) z := by
  obtain ⟨s,hs⟩ := hp
  refine ⟨insert f s,fun a ha => ?_⟩
  rw [a.stein f (ha f (Finset.mem_insert_self _ _))]
  exact hs a (fun _ h => ha _ (Finset.mem_insert_of_mem h))

theorem exists_value (p : P) : ∃ z, Stable p z := by
  induction p using wick_induction with
  | constant z => exact ⟨_,lit z⟩
  | add p q ih ik => exact ⟨_,ih.choose_spec.add ik.choose_spec⟩
  | scale c p ih => exact ⟨_,ih.choose_spec.scale c⟩
  | step f p ih => exact ⟨_,step f ih.choose_spec⟩

end Stable

def expect : P →ₗ[ℂ] ℂ where
  toFun p := (Stable.exists_value p).choose
  map_add' p q := (Stable.exists_value _).choose_spec.unique
    ((Stable.exists_value p).choose_spec.add (Stable.exists_value q).choose_spec)
  map_smul' c p := (Stable.exists_value _).choose_spec.unique
    ((Stable.exists_value p).choose_spec.scale c)

theorem stable (p : P) : Stable p (expect p) := (Stable.exists_value p).choose_spec

theorem expect_lit (z : ℂ) : expect (lit z) = z := (stable _).unique (.lit _)

theorem expect_one : expect 1 = 1 := expect_lit 1

theorem expect_adj (p : P) : expect (adj p) = conj (expect p) :=
  (stable _).unique (stable p).adjoint

theorem stein (f : R) (p : P) : expect (field f*p) = expect (d f p) :=
  (stable _).unique (Stable.step _ (stable _))

theorem expect_field (f : R) : expect (field f) = 0 := by
  simpa only [mul_one,d_one,map_zero] using stein f 1

theorem covariance (f g : R) : expect (field f * field g) = (avg (f*g):ℂ) := by
  rw [stein,d_field,expect_lit,B_symm]
  rfl

theorem expect_unique (L : P →ₗ[ℂ] ℂ) (one : L 1 = 1)
    (ibp : ∀ f p, L (field f*p) = L (d f p)) : L = expect := by
  apply LinearMap.ext
  intro p
  induction p using wick_induction with
  | constant z =>
    have e : lit z = z • (1:P) := (mul_one _).symm.trans (lit_mul z 1)
    rw [expect_lit,e,map_smul,one,smul_eq_mul,mul_one]
  | add p q ih ik => rw [map_add,map_add,ih,ik]
  | scale c p ih => rw [map_smul,map_smul,ih]
  | step f p ih => rw [ibp,stein,ih]

theorem expect_nonneg (p : P) (h : ∀ x, 0 ≤ (p.val x).re) : 0 ≤ (expect p).re := by
  obtain ⟨a,e,_⟩ := (stable p).jointly (stable p)
  rw [← e]
  exact a.nonneg p h

theorem expect_pos (p : P) (h : ∀ x, 0 ≤ (p.val x).re) (x : R) (hx : 0 < (p.val x).re) :
    0 < (expect p).re := by
  obtain ⟨s,hs⟩ := stable p
  obtain ⟨a,ha⟩ := Cylinder.covers (insert x s)
  rw [← hs a (fun _ h => ha _ (Finset.mem_insert_of_mem h))]
  exact a.faithful p h x (ha x (Finset.mem_insert_self _ _)) hx

#print axioms stable
#print axioms stein
#print axioms expect_one
#print axioms covariance
#print axioms expect_unique
#print axioms expect_pos
end ADM.Quantum.HalfFock
