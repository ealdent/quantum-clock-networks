import RetardedPolar

/-! # The smearing difference ignores the scalar potential

This cancellation holds for every admitted interaction, at arbitrary
scalar values. The lapse and all volume factors vary in the proof.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def Local (a : L) : Prop := ∀ f, V f a = c f * V 1 a

theorem Local.add {a b : L} (ha : Local a) (hb : Local b) : Local (a+b) := by
  intro f
  rw [map_add,map_add,ha f,hb f,mul_add]

theorem Local.mul {a b : L} (ha : Local a) (hb : Local b) : Local (a*b) := by
  intro f
  rw [V_mul,V_mul,ha f,hb f]
  ring

theorem local_scalar : Local scalar := by
  intro f
  rw [V_scalar,V_scalar,psi,psi,c_one,one_mul]

theorem local_w : Local metric.w := by
  intro f
  rw [V_w,V_w,chi,chi,c_one]
  ring

theorem local_v : Local metric.v := by
  intro f
  rw [V_v,V_v,chi,chi,c_one]
  ring

theorem local_lapse (s : R) : Local (Half.lapse s) := by
  intro f
  rw [V_lapse,V_lapse,chi,chi,c_one]
  ring

theorem local_interaction (u : Interaction) : Local u.val := by
  intro f
  rw [V_interaction,V_interaction,psi,psi,c_one]
  ring

theorem local_const (r : ℝ) : Local (constR L r) := local_interaction (Interaction.const r)

theorem local_weight : Local weight :=
  ((local_const _).mul local_scalar).mul local_w

theorem local_three : Local 3 := fun f => by rw [V_three,V_three,mul_zero]
theorem local_two : Local 2 := fun f => by rw [V_two,V_two,mul_zero]

theorem V_chi (f g : R) : V g (chi f) = c (f*g) * V 1 weight := by
  rw [chi,V_mul,V_c,zero_mul,zero_add,local_weight g,c_mul,mul_assoc]

theorem V_psi (f g : R) : V g (psi f) = c (f*g) * V 1 metric.w := by
  rw [psi,V_mul,V_c,zero_mul,zero_add,local_w g,c_mul,mul_assoc]

theorem Local.square {p : L} (hp : Local p) (h : Local (V 1 p)) (a b f g : R) :
    pol a b f g (fun x y => V y (V x p)) = 0 := by
  have e (x y : R) : V y (V x p) = c (x*y) * V 1 (V 1 p) := by
    rw [hp x,V_mul,V_c,zero_mul,zero_add,h y,c_mul,mul_assoc]
  rw [show (fun x y => V y (V x p)) = (fun x y => c (x*y) * V 1 (V 1 p)) from
    funext fun x => funext fun y => e x y]
  exact pol_joint a b f g (fun t => c t * V 1 (V 1 p))

theorem local_localTerm (u : Interaction) (Λ : ℝ) (s : R) : Local (localTerm u Λ s) :=
  ((local_two.mul (local_lapse _)).mul local_v).mul ((local_const _).add (local_interaction u))

theorem Local.neg {a : L} (ha : Local a) : Local (-a) := by
  intro f
  rw [V_neg,V_neg,ha f]
  ring

theorem local_V_lapse (s : R) : Local (V 1 (Half.lapse s)) := by
  rw [V_lapse,chi,c_one,one_mul]
  exact (((local_three.mul (local_const _)).mul local_weight).mul (local_lapse _)).neg

theorem local_V_v : Local (V 1 metric.v) := by
  rw [V_v,chi,c_one,one_mul]
  exact (local_three.mul local_weight).mul local_v

theorem local_V_interaction (u : Interaction) : Local (V 1 u.val) := by
  rw [V_interaction,psi,c_one,one_mul]
  exact (local_interaction (Chern.nextInteraction u)).mul local_w

theorem local_zero : Local 0 := fun f => by rw [map_zero,map_zero,mul_zero]

theorem pol_local (u : Interaction) (Λ : ℝ) (s a b f g : R) :
    pol a b f g (fun x y => V y (V x (localTerm u Λ s))) = 0 := by
  apply (local_localTerm u Λ s).square
  rw [localTerm,V_mul,V_mul,V_mul,V_two,map_add,V_const]
  exact ((((local_zero.mul (local_lapse s)).add
    (local_two.mul (local_V_lapse s))).mul local_v).add
      ((local_two.mul (local_lapse s)).mul local_V_v)).mul
      ((local_const _).add (local_interaction u)) |>.add
      (((local_two.mul (local_lapse s)).mul local_v).mul (local_zero.add (local_V_interaction u)))

#print axioms V_chi
#print axioms V_psi
#print axioms pol_local
end ADM.Quantum.Retarded
