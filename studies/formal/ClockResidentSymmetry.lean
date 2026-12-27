import Formal.ClockResidentTurn
import Formal.ClockResidentLocal

/-! Same full physical wavefunction and same local energy operator for
two opposite candidate rules and for doing nothing. A rule is additional
structure. In particular these permutations are not asserted to arise
by integrating a Schrödinger equation. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ} (A : RecordRule n)

def framed : Point n ≃ Point n := ⟨frame A,frame A,undo A,undo A⟩

def along (e : Mask n ≃ Mask n) : Point n ≃ Point n :=
  (framed A).trans ((e.prodCongr (Equiv.refl _)).trans (framed A))

def indexMap : Term n ≃ Term n where
  toFun p := (if p.2.isSome then p.1 else ahead p.1,p.2)
  invFun p := (if p.2.isSome then p.1 else back p.1,p.2)
  left_inv := by rintro ⟨i,_ | k⟩ <;> simp
  right_inv := by rintro ⟨i,_ | k⟩ <;> simp

theorem local_symmetry (h : 2 ≤ n) (p : Term n) (z : Point n) :
    (law A h).move (indexMap p) (along A turn z) =
    along A turn ((law A h).move p z) := by
  have eq (w : Point n) : step (indexMap p) (turn w.1,w.2) =
      (turn (step p w).1,(step p w).2) := by
    obtain ⟨i,_ | k⟩ := p <;> simp [step,indexMap,commute_link]
  simp only [law,along,framed,Equiv.trans_apply,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply,Equiv.coe_fn_mk,undo,eq]

theorem same_cost (h : 2 ≤ n) (z : Point n) :
    (law A h).cost (along A turn z) = (law A h).cost z := by
  simp only [law,along,framed,Equiv.trans_apply,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply,Equiv.coe_fn_mk,undo,penalty,count_turn]

theorem symmetry (h : 2 ≤ n) (f : Point n → ℂ) :
    (law A h).H (f ∘ along A turn) = (law A h).H f ∘ along A turn := by
  funext z
  simp only [Law.H,Law.P,Function.comp_apply,same_cost]
  congr 1
  rw [← Equiv.sum_comp indexMap (fun p =>
    (f (along A turn z) - f ((law A h).move p (along A turn z)))/2)]
  simp only [local_symmetry]

theorem undo_along (e : Mask n ≃ Mask n) : (along A e).symm = along A e.symm := rfl

theorem inverse_symmetry (h : 2 ≤ n) (f : Point n → ℂ) :
    (law A h).H (f ∘ along A turn.symm) = (law A h).H f ∘ along A turn.symm := by
  funext z
  have t := congrFun (symmetry A h (f ∘ (along A turn).symm)) ((along A turn).symm z)
  rw [Function.comp_assoc,Equiv.symm_comp_self] at t
  rw [← undo_along]
  simpa only [Function.comp_id,Function.comp_apply,Equiv.apply_symm_apply] using t.symm

theorem row_action (e : Mask n ≃ Mask n) (a : Mask n) (u : Data n) :
    along A e (a,u,A a u) = (e a,u,A (e a) u) := by
  simp [along,framed,frame]

theorem clockwise (a : Mask n) (u : Data n) (m : Mask n) :
    along plain turn (a,u,m) =
    (turn a,u,fun j => m j ^^ (bad a j && u.1.1 j)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  change (m j ^^ plain a u j ^^ plain (turn a) u j) = _
  simp only [plain,see,world,turn_local]
  cases bad a j <;> cases a j <;> cases u.1.1 j <;> simp [ink]

theorem anticlockwise (a : Mask n) (u : Data n) (m : Mask n) :
    along plain turn.symm (a,u,m) =
    (turn.symm a,u,fun j => m j ^^ (bad a (ahead j) && u.1.1 j)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  change (m j ^^ plain a u j ^^ plain (turn.symm a) u j) = _
  simp only [plain,see,world,back_local]
  cases bad a (ahead j) <;> cases a j <;> cases u.1.1 j <;> simp [ink]

def Compatible (h : 2 ≤ n) (U : Point n ≃ Point n) :=
  (∀ f, (law A h).H (f ∘ U) = (law A h).H f ∘ U) ∧ ∀ c, ray A c ∘ U = ray A c

theorem compatible (h : 2 ≤ n) :
    Compatible A h (Equiv.refl _) ∧ Compatible A h (along A turn) ∧
    Compatible A h (along A turn.symm) := by
  have eq (c : ℂ) : ray A c ∘ along A turn = ray A c := by
    funext z
    have t : penalty (frame A (along A turn z)) = penalty (frame A z) := same_cost A h z
    simp [ray,t]
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨symmetry _ h,eq⟩,⟨inverse_symmetry _ h,?_⟩⟩
  intro c
  funext z
  have t := congrFun (eq c) ((along A turn).symm z)
  rw [Function.comp_apply,Equiv.apply_symm_apply] at t
  exact t.symm

theorem all_tests {X : Type*} (h : 2 ≤ n) (U : Point n ≃ Point n)
    (hu : Compatible A h U) (c : ℂ)
    (test : Law (Point n) (Term n) → (Point n → ℂ) → X) :
    test (law A h) (ray A c ∘ U) = test (law A h) (ray A c) :=
  congrArg (test (law A h)) (hu.2 c)

end ClockNetwork.Resident.Ring
