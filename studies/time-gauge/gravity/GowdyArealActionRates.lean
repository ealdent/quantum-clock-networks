import GowdyArealAction

/-!
# Check the physical-area Hamiltonian against the field equation

For H(r,m,v), v is the spatial derivative of the field. The two
Hamilton equations are q_r = H_m and m_r = ∂x H_v. The second residual
is exactly the areal wave residual times the signed chart time.
-/
noncomputable section
namespace ADM.Gowdy.ArealAction
open ArealForm (u)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

variable {L r x ε : ℝ} {φ : Field}

theorem hamiltonian_m (ε L r m v : ℝ) :
    HasDerivAt (fun b => hamiltonian ε L r b v) (ε*m/(L*r)) m := by
  convert (((((hasDerivAt_id' m).pow 2).div_const r).add_const (r*v^2)).const_mul ε).div_const
    (2 * L) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem hamiltonian_v (ε L r m v : ℝ) :
    HasDerivAt (fun b => hamiltonian ε L r m b) (ε*r*v/L) v := by
  convert (((((hasDerivAt_id' v).pow 2).const_mul r).const_add (m^2/r)).const_mul ε).div_const
    (2 * L) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

def fieldRate (ε L : ℝ) (φ : Field) (r x : ℝ) :=
  deriv (fun m => hamiltonian ε L r m (dx φ (r/L,x))) (canonical ε L φ r x)

def current (ε L : ℝ) (φ : Field) (r x : ℝ) :=
  deriv (fun v => hamiltonian ε L r (canonical ε L φ r x) v) (dx φ (r/L,x))

theorem first (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (hφ : Regular φ) (x : ℝ) :
    HasDerivAt (fun b => φ (b/L,x)) (fieldRate ε L φ r x) r := by
  have he : fieldRate ε L φ r x = dt φ (r/L,x) / L := by
    rw [fieldRate,(hamiltonian_m _ _ _ _ _).deriv,canonical,u]
    dsimp
    field_simp
    rw [hε,one_mul]
  rw [he]
  exact field_deriv hL hr hφ x

theorem current_x (ε : ℝ) (hL : 0 < L) (hr : 0 < r) (hφ : Regular φ) (x : ℝ) :
    HasDerivAt (current ε L φ r) (ε*r*dx (dx φ) (r/L,x)/L) x := by
  have he : current ε L φ r = fun y => ε*r*dx φ (r/L,y)/L := by
    funext y
    exact (hamiltonian_v _ _ _ _ _).deriv
  rw [he]
  exact ((hφ.xx (r/L,x) (div_pos hr hL)).const_mul (ε*r)).div_const L

theorem canonical_rate (ε : ℝ) (hL : 0 < L) (hr : 0 < r) (hφ : Regular φ) (x : ℝ) :
    HasDerivAt (fun b => canonical ε L φ b x)
      (ε * (dt φ (r/L,x) + (r/L) * dt (dt φ) (r/L,x))) r := by
  have ht := (hasDerivAt_id' r).div_const L
  have he := (hφ.tt (r/L,x) (div_pos hr hL)).comp r ht
  convert (ht.mul he).const_mul (ε * L) using 1
  dsimp
  field_simp

theorem residual (ε : ℝ) (hL : 0 < L) (hr : 0 < r) (hφ : Regular φ) (x : ℝ) :
    deriv (fun b => canonical ε L φ b x) r - deriv (current ε L φ r) x =
      ε * (r/L) * wave φ (r/L,x) := by
  rw [(canonical_rate ε hL hr hφ x).deriv,(current_x ε hL hr hφ x).deriv,wave]
  dsimp
  field_simp
  ring

theorem second_iff (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (hφ : Regular φ) (x : ℝ) :
    HasDerivAt (fun b => canonical ε L φ b x) (deriv (current ε L φ r) x) r ↔
      wave φ (r/L,x) = 0 := by
  have hs : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  have hn := mul_ne_zero hs (div_pos hr hL).ne'
  rw [← mul_eq_zero_iff_left hn,← residual ε hL hr hφ x,sub_eq_zero]
  refine ⟨HasDerivAt.deriv, fun h => ?_⟩
  rw [← h,(canonical_rate ε hL hr hφ x).deriv]
  exact canonical_rate ε hL hr hφ x

theorem hamilton_iff (hε : ε^2 = 1) (hL : 0 < L) (hφ : Regular φ) :
    (∀ r : ℝ, 0 < r → ∀ x,
      HasDerivAt (fun b => φ (b/L,x)) (fieldRate ε L φ r x) r ∧
      HasDerivAt (fun b => canonical ε L φ b x) (deriv (current ε L φ r) x) r) ↔
      Solves φ := by
  constructor
  · rintro h ⟨t,x⟩ ht
    have hr := mul_pos (show 0 < t from ht) hL
    have e := (second_iff hε hL hr hφ x).mp (h _ hr x).2
    rwa [mul_div_cancel_right₀ _ hL.ne'] at e
  intro h r hr x
  exact ⟨first hε hL hr hφ x,(second_iff hε hL hr hφ x).mpr (h _ (div_pos hr hL))⟩

#print axioms hamiltonian_m
#print axioms hamiltonian_v
#print axioms fieldRate
#print axioms current
#print axioms first
#print axioms current_x
#print axioms canonical_rate
#print axioms residual
#print axioms second_iff
#print axioms hamilton_iff

end ADM.Gowdy.ArealAction
