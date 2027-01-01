import HalfStationarySeparation
import ChernDerivative

/-!
# Adjoining a single integrated gravitational Chern–Simons label

Every wave in this algebra is a finite sum of powers of the unsmeared
gravitational observable times the original stationary tests. The
construction does not require any freeness of this presentation.
-/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

def Admits (u : Interaction) (a : L) := Stationary.Admits u a ∨ a = Chern.label

abbrev Test (u : Interaction) := ↥(domain (Admits u))

variable (u : Interaction) {a : L}

theorem old (h : Stationary.Admits u a) : Admits u a := .inl h

theorem low (h : Low a) : Admits u a := old u (Stationary.low u h)
theorem clock (f : R) : Admits u (generator Stationary.identity f) := old u (Stationary.clock u f)
theorem energy (f : R) : Admits u (generator u f) := old u (Stationary.energy u f)
theorem gravity : Admits u Chern.label := .inr rfl

theorem Admits.bound {u : Interaction} (h : Admits u a) :
    ∃ c : ℝ, c ≤ 3/4 ∧ Eigen a c := by
  rcases h with h | rfl
  · obtain ⟨c,hc,_,e⟩ := h.bound
    exact ⟨c,hc,e⟩
  exact ⟨0,by norm_num,Chern.weight_zero⟩

def lowering : Stationary.Lowering (Admits u) where
  low := low u
  cross ha hb N := by
    obtain ⟨c,hc,e⟩ := ha.bound
    obtain ⟨d,hd,f⟩ := hb.bound
    exact ⟨_,by linarith,Half.gamma_weight e f N⟩

def theta : Module.End ℂ (Test u) := Weight.insert (gravity u)

def lift (n : ℕ) : Stationary.Test u →ₗ[ℂ] Test u :=
  (theta u ^ n).comp (Submodule.inclusion (domain_mono (fun _ => old u)))

theorem lift_zero (p : Stationary.Test u) : (lift u 0 p).val = p.val := rfl

theorem lift_succ (n : ℕ) (p : Stationary.Test u) :
    lift u (n+1) p = theta u (lift u n p) := by
  rw [lift,pow_succ']
  rfl

theorem theta_val (p : Test u) (z : Q) :
    (theta u p).val.val z = (region.calculus.value z Chern.label : ℂ) * p.val.val z :=
  mult_apply _ _ _

theorem lift_at (n : ℕ) (p : Stationary.Test u) (z : Q) :
    (lift u n p).val.val z = (region.calculus.value z Chern.label : ℂ)^n * p.val.val z := by
  induction n with
  | zero => rw [lift_zero,pow_zero,one_mul]
  | succ n ih => rw [lift_succ,theta_val,ih,pow_succ',mul_assoc]

theorem lift_insert (n : ℕ) (ha : Stationary.Admits u a) (p : Stationary.Test u) :
    lift u n (Weight.insert ha p) = Weight.insert (old u ha) (lift u n p) := by
  apply OrderTest.ext
  intro z
  rw [lift_at,insert_val,insert_val,mult_apply,mult_apply,lift_at,mul_left_comm]

def scalarSection : P →ₗ[ℂ] Test u := (lift u 0).comp (Stationary.scalarSection u)

theorem scalar_one : scalarSection u 1 = start _ := by
  rw [scalarSection,LinearMap.comp_apply,Stationary.scalar_one]
  rfl

theorem scalar_field (f : R) (p : P) :
    scalarSection u (HalfFock.field f * p) = Weight.insert (clock u f) (scalarSection u p) := by
  rw [scalarSection,LinearMap.comp_apply,Stationary.scalar_field,lift_insert]
  rfl

/-- Generation by powers of θ with coefficients in the stationary test space. -/
theorem lift_induction (F : Test u → Prop)
    (step : ∀ n p, F (lift u n p))
    (add : ∀ p q, F p → F q → F (p+q))
    (scale : ∀ (c : ℂ) p, F p → F (c • p)) (p : Test u) : F p := by
  let G := fun x : Test u => ∀ (n : ℕ) (q : Stationary.Test u), F (OrderTest.times (lift u n q) x)
  have hm : G p := by
    refine Weight.induction G ?_ ?_ ?_ ?_ p
    · intro n q
      rw [show OrderTest.times (lift u n q) (start _) = lift u n q by
        apply OrderTest.ext
        intro z
        rw [OrderTest.times_val,start,seed_apply,mul_one]]
      exact step n q
    · intro x y hx hy n q
      convert add _ _ (hx n q) (hy n q) using 1
      apply OrderTest.ext
      intro z
      simp only [OrderTest.times_val,Submodule.coe_add,Pi.add_apply,mul_add]
    · intro c x hx n q
      convert scale c _ (hx n q) using 1
      apply OrderTest.ext
      intro z
      simp only [OrderTest.times_val,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
      ring
    · intro a ha x hx n q
      rcases ha with ha | rfl
      · convert hx n (Weight.insert ha q) using 1
        apply OrderTest.ext
        intro z
        rw [lift_insert,OrderTest.times_val,OrderTest.times_val,insert_val,insert_val,
          mult_apply,mult_apply,mul_assoc,mul_left_comm]
      convert hx (n+1) q using 1
      apply OrderTest.ext
      intro z
      rw [lift_succ,OrderTest.times_val,OrderTest.times_val,theta_val,insert_val,mult_apply,
        mul_assoc,mul_left_comm]
  convert hm 0 (start _) using 1
  apply OrderTest.ext
  intro z
  rw [OrderTest.times_val,lift_zero,start,seed_apply,one_mul]

#print axioms lowering
#print axioms lift_at
#print axioms lift_insert
#print axioms lift_induction
end ADM.Quantum.GravStationary
