import TorusCanonicalShearGateLaunch

/-! # Insert any neutral spectator occupation without changing the driven shear slot -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open Fluct (Rest seat seat_eq seat_succ seats_cover)
open AntiWick.Infinite (ket component vacuum)

namespace Spectator
def seats (k : AllMode) : (ℕ × Rest k) ≃ AllOcc :=
  Equiv.ofBijective (fun p => seat k p.1 p.2) (by
    constructor
    · rintro ⟨n,x⟩ ⟨m,y⟩ h
      exact Prod.ext ((seat_eq k n m x y).mp h).1 ((seat_eq k n m x y).mp h).2
    · intro μ
      obtain ⟨n,x,h⟩ := seats_cover k μ
      exact ⟨(n,x),h.symm⟩)

variable {k : AllMode}
def index (r : Rest k) : Equiv.Perm AllOcc := by
  classical
  exact (seats k).symm.trans ((Equiv.prodCongr (Equiv.refl ℕ)
    (Equiv.swap (⟨0,by simp⟩ : Rest k) r)).trans (seats k))

theorem index_seat (r : Rest k) (n : ℕ) (x : Rest k) :
    index r (seat k n x) = seat k n (Equiv.swap (⟨0,by simp⟩ : Rest k) r x) := by
  change seats k ((Equiv.prodCongr _ _) ((seats k).symm (seats k (n,x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem index_self (r : Rest k) : index r r.val = 0 := by
  simpa [seat] using index_seat r 0 r

theorem charge (r : Rest k) (hr : momentum r.val = 0) (μ : AllOcc) :
    momentum (index r μ) = momentum μ := by
  have hc (x : Rest k) :
      momentum (Equiv.swap (⟨0,by simp⟩ : Rest k) r x).val = momentum x.val := by
    let o : Rest k := ⟨0,by simp⟩
    change momentum (Equiv.swap o r x).val = _
    have hz : momentum o.val = 0 := by ext; simp [momentum,o]
    by_cases h : x = o
    · rw [h,Equiv.swap_apply_left,hz,hr]
    by_cases h' : x = r
    · rw [h',Equiv.swap_apply_right,hz,hr]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  obtain ⟨n,x,rfl⟩ := seats_cover k μ
  rw [index_seat]
  ext j
  simp only [seat,momentum,Multiset.map_add,Multiset.sum_add]
  exact congrArg (_ + ·) (congrFun (hc x) j)

def twist (r : Rest k) (hr : momentum r.val = 0) : Twist where
  index := index r
  phase := fun _ => 1
  modulus _ := norm_one
  charge := charge r hr

theorem leaves (r : Rest k) (hr : momentum r.val = 0) :
    (twist r hr).leaves k := by
  intro μ
  obtain ⟨n,x,rfl⟩ := seats_cover k μ
  refine ⟨rfl,?_⟩
  change index r _ = k ::ₘ index r _
  rw [← seat_succ,index_seat,index_seat,seat_succ]

theorem twist_vacuum (r : Rest k) (hr : momentum r.val = 0) :
    (twist r hr).op vacuum = ket r.val hr := by
  apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  have he : index r μ = 0 ↔ μ = r.val :=
    (congrArg (index r μ = ·) (index_self r).symm).to_iff.trans (index r).injective.eq_iff
  rw [Twist.op_apply,vacuum,ket_apply,ket_apply]
  simp [twist,he]

#print axioms twist_vacuum
#print axioms leaves
end Spectator
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
