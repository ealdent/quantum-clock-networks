import TorusCanonicalHom

/-! # From canonical equations at each pair to a map of all finite instruments. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}
/-- A phase convention may be chosen separately at each support. -/
structure Scheme where
  p : Site → ℂ
  q : Site → ℂ
  apply : Finset Site → Motion
  acts : ∀ A, Acts (apply A) A p q

namespace Scheme
variable (S : Scheme) {A B : Finset Site} {P : End}

def restrict (A : Finset Site) : Physical := (S.acts A).good.restrict

theorem preserves (hp : Supported A P) :
    Supported A (observe (S.restrict A) P) :=
  (S.acts A).preserves hp

theorem installs (hp : Supported A P) :
    Supported A (observe (S.restrict A).symm P) :=
  (S.acts A).installs hp

theorem agree (hp : Supported A P) (hq : Supported B P) :
    observe (S.restrict A) P = observe (S.restrict B) P :=
  ((S.acts A).agree (S.acts (A ∪ B)) hp Finset.subset_union_left).trans
    ((S.acts B).agree (S.acts (A ∪ B)) hq Finset.subset_union_right).symm

theorem agree_inv (hp : Supported A P) (hq : Supported B P) :
    observe (S.restrict A).symm P = observe (S.restrict B).symm P :=
  ((S.acts A).agree_inv (S.acts (A ∪ B)) hp Finset.subset_union_left).trans
    ((S.acts B).agree_inv (S.acts (A ∪ B)) hq Finset.subset_union_right).symm

def read (P : instruments) : instruments :=
  ⟨observe (S.restrict (region P)) P.val,mem_instruments.mpr
    ⟨_,S.preserves (region_ok P).1,by rw [←observe_star]; exact S.preserves (region_ok P).2⟩⟩

def put (P : instruments) : instruments :=
  ⟨observe (S.restrict (region P)).symm P.val,mem_instruments.mpr
    ⟨_,S.installs (region_ok P).1,by rw [←observe_star]; exact S.installs (region_ok P).2⟩⟩

theorem read_apply (P : instruments) (hp : Supported A P.val) :
    (S.read P).val = observe (S.restrict A) P.val :=
  S.agree (region_ok P).1 hp

theorem put_apply (P : instruments) (hp : Supported A P.val) :
    (S.put P).val = observe (S.restrict A).symm P.val :=
  S.agree_inv (region_ok P).1 hp

theorem read_put (P : instruments) : S.read (S.put P) = P := by
  apply Subtype.ext
  rw [S.read_apply _ (S.installs (region_ok P).1),S.put_apply _ (region_ok P).1,observe_inv]

theorem put_read (P : instruments) : S.put (S.read P) = P := by
  apply Subtype.ext
  rw [S.put_apply _ (S.preserves (region_ok P).1),S.read_apply _ (region_ok P).1,observe_reverse]

#print axioms preserves
#print axioms installs
#print axioms agree
#print axioms agree_inv
#print axioms read_apply
#print axioms put_apply
#print axioms read_put
#print axioms put_read

end Scheme

end ADM.Quantum.Osgood.Quadratic.Canonical
