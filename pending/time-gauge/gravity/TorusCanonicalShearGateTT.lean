import TorusCanonicalShearGateToggle

/-! # Signed occupation maps and their actual support -/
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

structure Twist where
  index : Equiv.Perm AllOcc
  phase : AllOcc → ℂ
  modulus : ∀ μ, ‖phase μ‖ = 1
  charge : ∀ μ, momentum (index μ) = momentum μ

namespace Twist
variable (T : Twist) (x : Space)

def spin : Space :=
  ⟨fun μ => T.phase μ * x (T.index μ),by
    apply memℓp_gen
    have hs := (memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp x)
    simpa only [norm_mul,T.modulus,one_mul,Function.comp_apply] using T.index.summable_iff.mpr hs⟩

theorem spin_norm : ‖T.spin x‖ = ‖x‖ := by
  have he (μ : AllOcc) : ‖T.spin x μ‖ = ‖x (T.index μ)‖ := by
    change ‖T.phase μ * x (T.index μ)‖ = _
    rw [norm_mul,T.modulus,one_mul]
  rw [lp.norm_eq_tsum_rpow (by norm_num) (T.spin x),lp.norm_eq_tsum_rpow (by norm_num) x]
  simp only [he]
  rw [T.index.tsum_eq (fun μ => ‖x μ‖ ^ (2 : ENNReal).toReal)]

def iso : Space →ₗᵢ[ℂ] Space where
  toFun := T.spin
  map_add' x y := lp.ext (funext fun μ => mul_add (T.phase μ) (x (T.index μ)) (y (T.index μ)))
  map_smul' z x := lp.ext (funext fun μ => mul_left_comm (T.phase μ) z (x (T.index μ)))
  norm_map' := T.spin_norm

def full := T.iso.toContinuousLinearMap

theorem full_apply (μ : AllOcc) : T.full x μ = T.phase μ * x (T.index μ) := rfl

def op : End :=
  (T.full.comp neutral.subtypeL).codRestrict neutral fun x μ hm => by
    change T.phase μ * x.val (T.index μ) = 0
    rw [x.property (T.index μ) (by rwa [T.charge]),mul_zero]

theorem op_apply (x : ↥neutral) (μ : AllOcc) :
    (T.op x).val μ = T.phase μ * x.val (T.index μ) := rfl

theorem norm_op (x : ↥neutral) : ‖T.op x‖ = ‖x‖ := T.spin_norm x.val

variable {k : AllMode}

def leaves (k : AllMode) : Prop :=
  ∀ μ, T.phase (k ::ₘ μ) = T.phase μ ∧ T.index (k ::ₘ μ) = k ::ₘ T.index μ

theorem away (h : T.leaves k) (r : Fluct.Rest k) : k ∉ T.index r.val := by
  intro hk
  obtain ⟨ν,hν⟩ := Multiset.exists_cons_of_mem hk
  have he : r.val = k ::ₘ T.index.symm ν := by
    apply T.index.injective
    rw [hν,(h _).2,Equiv.apply_symm_apply]
  exact r.property (he.symm ▸ Multiset.mem_cons_self _ _)

def rest (h : T.leaves k) (r : Fluct.Rest k) : Fluct.Rest k := ⟨_,T.away h r⟩

theorem seats (h : T.leaves k) (n : ℕ) (r : Fluct.Rest k) :
    T.phase (Fluct.seat k n r) = T.phase r.val ∧
    T.index (Fluct.seat k n r) = Fluct.seat k n (T.rest h r) := by
  induction n with
  | zero => simp [Fluct.seat,rest]
  | succ n ih =>
    rw [Fluct.seat_succ,Fluct.seat_succ,(h _).1,(h _).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem fixes (h : T.leaves k) : SlotAlgebra.fixes T.full k := by
  intro n m
  change T.full * Fluct.E k n m = Fluct.E k n m * T.full
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext μ
  obtain ⟨a,r,rfl⟩ := Fluct.seats_cover k μ
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,T.full_apply,
    (T.seats h a r).1,(T.seats h a r).2,Fluct.E_coord,Fluct.E_coord]
  split
  · rw [T.full_apply,(T.seats h m r).1,(T.seats h m r).2]
  · rw [mul_zero]

theorem support (i : Site) (h : ∀ k, k ≠ left i → k ≠ right i → T.leaves k) :
    Supported {i} T.op := by
  refine ⟨T.full,fun _ => rfl,fun k hk => T.fixes (h k ?_ ?_)⟩
  · exact hk i (Finset.mem_singleton_self _) true
  · exact hk i (Finset.mem_singleton_self _) false

theorem commutes (i : Site) (h : ∀ k, k ≠ left i → k ≠ right i → T.leaves k)
    (A : Detector) (hl : ∀ z w, A.value (Function.update z (left i) w) = A.value z)
    (hr : ∀ z w, A.value (Function.update z (right i) w) = A.value z) :
    Commute T.op A.act := by
  have e : Commute T.full A.op := by
    apply SlotAlgebra.commute (fun k => k ≠ left i ∧ k ≠ right i)
      (fun k hk => T.fixes (h k hk.1 hk.2))
    intro k hk n m
    by_cases hkl : k = left i
    · subst k
      exact Fluct.E_commutes (C:=A.toProbe) hl n m
    · obtain rfl := by_contra fun he => hk ⟨hkl,he⟩
      exact Fluct.E_commutes (C:=A.toProbe) hr n m
  change T.op * A.act = A.act * T.op
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun e.eq x.val

#print axioms spin_norm
#print axioms support
#print axioms commutes
end Twist
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
