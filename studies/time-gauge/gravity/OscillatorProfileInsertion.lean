import OscillatorProfileRecurrence

/-! # From the constant mode to arbitrary smooth smearings -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200
namespace Fixed
open Moments (coord)


theorem test_layer {p : P} {n : ℕ} (h : Layer n p) (a : ℝ) (X : Vec R) :
    Layer n (test a X p) := by
  induction h with
  | const z =>
    rw [test,LinearMap.sub_apply,LinearMap.smul_apply,D_lit,number_lit,smul_zero,sub_zero]
    exact .zero _
  | zero n => rw [map_zero]; exact .zero n
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | scale c _ ih => rw [map_smul]; exact .scale c ih
  | up f h ih =>
    rw [test_rise]
    exact .add (.add (.up f ih) (.scale _ (.up _ h))) (.scale _ (.up _ h))

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {a : ℝ} {J : P →ₗ[ℂ] E}

private theorem coeff_ne (a : ℝ) (k : ℕ) :
    (((k+1:ℕ):ℂ) * (Complex.I / 2 - (a:ℂ))) ≠ 0 := by
  apply mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
  intro h
  have e := congrArg Complex.im h
  norm_num [div_eq_mul_inv,Complex.mul_im] at e

/-- Invariance generates zero-mean label insertions from a single
extra creation with the constant profile. -/
theorem Invariant.insert (h : Invariant a J) (p : P) (k : ℕ)
    (hp : J (((rise 1)^(k+1)) p) = 0)
    (hd : ∀ X, J (((rise 1)^(k+1)) (test a X p)) = 0) (f : R) :
    J (((rise 1)^k) (rise f p)) = 0 := by
  letI : Module ℝ E := Module.compHom E (algebraMap ℝ ℂ)
  let F : R →ₗ[ℝ] E := {
    toFun := fun g => J (rise g (((rise 1)^k) p))
    map_add' := fun g t => by rw [rise_add,map_add]
    map_smul' := fun r g => by rw [rise_smul,map_smul]; rfl }
  have deriv (i : I) (g : R) : F (chart.d i g) = 0 := by
    let X := coord i g
    have z := h X (((rise 1)^(k+1)) p)
    rw [pow_rule (test_constant a X) (rise_commute 1 _) k p,
      map_add,hd,zero_add,map_smul] at z
    have b := (smul_eq_zero.mp z).resolve_left (coeff_ne a k)
    dsimp only [X] at b
    rw [div_coord] at b
    exact b
  have z : F 1 = 0 := by
    rw [pow_succ',Module.End.mul_apply] at hp
    exact hp
  have e := DensityCov.average_unique F deriv f
  rw [z,smul_zero] at e
  rw [pow_swap (rise_commute 1 f)]
  exact e

private theorem start (h : Invariant a J) (ha : a ≠ 0) {p : P} {n : ℕ}
    (hp : Layer n p) (hn : n = 0) (k : ℕ) : J (((rise 1)^(k+1)) p) = 0 := by
  induction hp with
  | const z =>
    rw [←mul_one (lit z),lit_mul,map_smul,map_smul,h.constant_mode ha,smul_zero]
  | zero n => rw [map_zero,map_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih hn,ik hn,zero_add]
  | scale c _ ih => rw [map_smul,map_smul,ih hn,smul_zero]
  | up _ _ _ => contradiction

private theorem extend (h : Invariant a J) (n : ℕ)
    (u : ∀ p, Layer n p → ∀ k : ℕ, J (((rise 1)^(k+1)) p) = 0)
    {p : P} {m : ℕ} (hp : Layer m p) (hm : m = n+1) (k : ℕ) :
    J (((rise 1)^k) p) = 0 := by
  induction hp with
  | const _ => contradiction
  | zero _ => rw [map_zero,map_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih hm,ik hm,zero_add]
  | scale c _ ih => rw [map_smul,map_smul,ih hm,smul_zero]
  | @up f l p hq _ =>
    obtain rfl := Nat.succ.inj hm
    exact h.insert p k (u _ hq k) (fun X => u _ (test_layer hq a X) k) f

theorem Invariant.all_modes (h : Invariant a J) (ha : a ≠ 0) (p : P) (f : R) :
    J (rise f p) = 0 := by
  have u (n : ℕ) : ∀ p, Layer n p → ∀ k : ℕ, J (((rise 1)^(k+1)) p) = 0 := by
    induction n with
    | zero => exact fun _ hp => start h ha hp rfl
    | succ n ih => exact fun _ hp k => extend h n ih hp rfl (k+1)
  obtain ⟨N,x,hx,rfl⟩ := decompose p
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simpa only [pow_zero,Module.End.one_apply] using
    extend h i (u i) (.up f (hx i)) rfl 0

#print axioms Invariant.insert
#print axioms Invariant.all_modes
end Fixed
end ADM.Quantum.HalfFock.Oscillator.Profile
