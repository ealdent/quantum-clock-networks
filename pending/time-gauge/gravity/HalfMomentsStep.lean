import HalfVarianceLift
import DensityCovMean

/-!
# Invariant linear functionals are determined by constant-smearing powers

The density argument is algebraic. The functional need not be continuous,
positive or normalized. Iterated shift derivatives keep the polynomial
induction closed when a generator is moved across a product.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open TorusSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1100000

def Invariant (ℓ : P →ₗ[ℂ] ℂ) : Prop := ∀ X p, ℓ (D X p) = 0

theorem power (T : Module.End ℂ P) (hm : ∀ p q, T (p*q) = T p * q + p * T q)
    (p : P) (n : ℕ) :
    T (p^(n+1)) = ((n:ℂ)+1) • (T p * p^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),hm,ih,smul_mul_assoc,mul_assoc,← pow_succ,mul_comm _ (T p),
      Nat.cast_succ,add_smul ((n:ℂ)+1) 1,one_smul]

def coord (i : I) (a : R) : Vec R := fun j => if j = i then a else 0

theorem coord_transport (i : I) (a f : R) :
    transport (coord i a) f = a * chart.d i f + (1/2:ℝ) • (chart.d i a * f) := by
  simp [transport,Electric.Chart.dir,Electric.Chart.div,coord,ite_mul,apply_ite]

def probe (ℓ : P →ₗ[ℂ] ℂ) (p : P) : R →ₗ[ℝ] ℂ where
  toFun f := ℓ (field f * p)
  map_add' f g := by rw [field_add,add_mul,map_add]
  map_smul' r f := by rw [field_smul,smul_mul_assoc,map_smul]; rfl

theorem probe_apply (ℓ : P →ₗ[ℂ] ℂ) (p : P) (f : R) :
    probe ℓ p f = ℓ (field f * p) := rfl

variable {ℓ : P →ₗ[ℂ] ℂ}

theorem Invariant.insert (H : Invariant ℓ) (p : P) (n : ℕ)
    (hp : ℓ (field 1 ^ (n+1) * p) = 0)
    (hd : ∀ X, ℓ (field 1 ^ (n+1) * D X p) = 0) (f : R) :
    ℓ (field 1 ^ n * (field f * p)) = 0 := by
  have hz (X : Vec R) : probe ℓ (field 1 ^ n * p) (transport X 1) = 0 := by
    have he := H X (field 1 ^ (n+1) * p)
    rw [D_mul,power _ (D_mul X),D_field,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      mul_assoc,map_add,hd,add_zero,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).resolve_left Complex.I_ne_zero
  have hzero (i : I) (a : R) : probe ℓ (field 1 ^ n * p) (chart.d i a) = 0 := by
    have he := hz (coord i a)
    rw [coord_transport,Derivation.map_one_eq_zero,mul_zero,zero_add,mul_one,
      map_smul,smul_eq_zero] at he
    exact he.resolve_left (by norm_num)
  have he := DensityCov.average_unique (probe ℓ (field 1 ^ n * p)) hzero f
  rw [probe_apply,probe_apply,← mul_assoc (field 1),← pow_succ',hp,smul_zero] at he
  rwa [mul_left_comm]

private def iter : List (Vec R) → Module.End ℂ P
  | [] => LinearMap.id
  | X :: xs => (iter xs).comp (D X)

private theorem iter_cons (X : Vec R) (xs : List (Vec R)) (p : P) :
    iter (X::xs) p = iter xs (D X p) := rfl

private def Kills (ℓ : P →ₗ[ℂ] ℂ) (p : P) : Prop :=
  ∀ (xs : List (Vec R)) (n : ℕ), ℓ (field 1 ^ n * iter xs p) = 0

theorem Invariant.zero (H : Invariant ℓ) (h : ∀ n : ℕ, ℓ (field 1 ^ n) = 0) : ℓ = 0 := by
  have hall (p : P) : Kills ℓ p := by
    induction p using polys_induction with
    | constant z =>
      intro xs n
      cases xs with
      | nil =>
        change ℓ (field 1 ^ n * lit z) = 0
        rw [mul_comm,lit_mul,map_smul,h,smul_zero]
      | cons X xs => rw [iter_cons,D_lit,map_zero,mul_zero,map_zero]
    | add p q ih ik =>
      intro xs n
      rw [map_add,mul_add,map_add,ih xs n,ik xs n,zero_add]
    | step f p ih =>
      intro xs n
      induction xs generalizing f p with
      | nil => exact H.insert p n (ih [] _) (fun X => ih [X] _) f
      | cons X xs hxs =>
        rw [iter_cons,D_mul,D_field,smul_mul_assoc,map_add,map_smul,mul_add,
          mul_smul_comm,map_add,map_smul,hxs _ _ ih,smul_zero,zero_add]
        exact hxs _ _ (fun ys k => ih (X::ys) k)
  apply LinearMap.ext
  intro p
  have e := hall p [] 0
  rw [pow_zero,one_mul] at e
  exact e

theorem Invariant.ext {m : P →ₗ[ℂ] ℂ} (H : Invariant ℓ) (G : Invariant m)
    (h : ∀ n : ℕ, ℓ (field 1 ^ n) = m (field 1 ^ n)) : ℓ = m := by
  have he : Invariant (ℓ-m) := fun X p => by rw [LinearMap.sub_apply,H X p,G X p,sub_zero]
  exact sub_eq_zero.mp (he.zero fun n => by rw [LinearMap.sub_apply,h,sub_self])

#print axioms Invariant.insert
#print axioms Invariant.zero
#print axioms Invariant.ext
end ADM.Quantum.HalfFock.Moments
