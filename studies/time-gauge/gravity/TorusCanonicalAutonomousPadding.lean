import TorusCanonicalAutonomousScreen
/-! # Direct probability of a complete record without measuring the program index -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

open scoped Classical

theorem mask_born (σ : ∀ j, A j → κ) (c : κ) (z : Book A) :
    (⟪z,mask σ c z⟫_ℂ).re = ∑ i, ∑ j, if σ i j = c then ‖z i j‖^2 else 0 := by
  rw [PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mask_at]
  split
  · exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [inner_zero_right,Complex.zero_re]

/-- All preparatory layers give a single 'busy' status. On the idle
layers the mark is just the stored record, irrespective of the program index. -/
def stamp {ι : Type} (A : ι → Type) (i : ι) (N : ℕ) :
    ∀ j, enlarged A i N j → Option (A i)
  | .inl _,_ => none
  | .inr _,o => some o

def success (ι : Type) [Fintype ι] (N : ℕ) : ℝ :=
  (N+1 : ℝ) * ‖factor (ι ⊕ Fin (N+1))‖^2

def busy (ι : Type) [Fintype ι] (N : ℕ) : ℝ :=
  Fintype.card ι * ‖factor (ι ⊕ Fin (N+1))‖^2

theorem weights (ι : Type) [Fintype ι] (N : ℕ) : busy ι N + success ι N = 1 := by
  rw [busy,success,← add_mul]
  have h := balance (Sum.inr (0 : Fin (N+1)) : ι ⊕ Fin (N+1))
  simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h

variable (m : Program A κ) (V : Pathway A) (i : ι) (N : ℕ)

theorem direct_success (x : System) (o : A i) :
    let z := encode (pad m i N) (longer V i N) x
    (⟪z,mask (stamp A i N) (some o) z⟫_ℂ).re = success ι N * ‖V i x o‖^2 := by
  let z := encode (pad m i N) (longer V i N) x
  change (⟪z,mask (stamp A i N) (some o) z⟫_ℂ).re = _
  rw [mask_born,Fintype.sum_sum_type]
  have left (j : ι) : (∑ l, if stamp A i N (.inl j) l = some o
      then ‖z (.inl j) l‖^2 else 0) = 0 := by simp [stamp]
  have right (j : Fin (N+1)) : (∑ l, if stamp A i N (.inr j) l = some o
      then ‖z (.inr j) l‖^2 else 0) =
      ‖factor (ι ⊕ Fin (N+1))‖^2 * ‖V i x o‖^2 := by
    rw [Finset.sum_eq_single (show enlarged A i N (.inr j) from o)]
    · rw [if_pos (show stamp A i N (.inr j) o = some o from rfl)]
      exact (congrArg (fun w : System => ‖w‖^2) (idle_at m V i N x j o)).trans
        (by rw [norm_smul,mul_pow])
    · exact fun b _ hb => if_neg fun he => hb (Option.some.inj he)
    simp
  simp_rw [left,right]
  rw [Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,success,mul_assoc]

theorem direct_busy (x : System) :
    let z := encode (pad m i N) (longer V i N) x
    (⟪z,mask (stamp A i N) none z⟫_ℂ).re = busy ι N * ‖x‖^2 := by
  let z := encode (pad m i N) (longer V i N) x
  change (⟪z,mask (stamp A i N) none z⟫_ℂ).re = _
  rw [mask_born,Fintype.sum_sum_type]
  have left (j : ι) : (∑ l, if stamp A i N (.inl j) l = none
      then ‖z (.inl j) l‖^2 else 0) = ‖factor (ι ⊕ Fin (N+1))‖^2 * ‖x‖^2 := by
    have hr : ∀ l, stamp A i N (.inl j) l = none := fun _ => rfl
    simp only [hr, if_true]
    rw [← PiLp.norm_sq_eq_of_L2]
    unfold z
    rw [encode_at,norm_smul,LinearIsometry.norm_map,mul_pow]
  have right (j : Fin (N+1)) : (∑ l, if stamp A i N (.inr j) l = none
      then ‖z (.inr j) l‖^2 else 0) = 0 := by simp [stamp]
  simp_rw [left,right]
  rw [Finset.sum_const_zero,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,busy,mul_assoc]

#print axioms mask_born
#print axioms weights
#print axioms direct_success
#print axioms direct_busy

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
