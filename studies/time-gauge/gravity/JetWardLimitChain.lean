import JetWardLimitPolynomial

/-! # Arbitrary right-nested commutators and separated smears -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1500000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {k l d b : ℕ} {P Q W : OpNet E}

def comm (P Q : OpNet E) := P*Q-Q*P

theorem comm_left (P Q W : OpNet E) : comm (P-Q) W = comm P W - comm Q W := by
  simp only [comm,sub_mul,mul_sub]
  abel

theorem comm_right (P Q W : OpNet E) : comm P (Q-W) = comm P Q - comm P W := by
  simp only [comm,sub_mul,mul_sub]
  abel

theorem jacobi (P Q W : OpNet E) :
    comm (comm P Q) W = comm P (comm Q W) - comm Q (comm P W) := by
  simp only [comm,sub_mul,mul_sub,mul_assoc]
  abel

theorem Degree.comm (hp : Degree A k P) (hq : Degree A l Q) :
    Degree A (k+l) (comm P Q) :=
  (hp.mul hq).sub (by rw [Nat.add_comm]; exact hq.mul hp)

theorem Silent.comm (hs : Silent A d b W) (hp : Degree A k P) (h : l+k=d) :
    Silent A l b (comm P W) := (hs.left hp h).sub (hs.right hp h)

theorem silent_zero (A : Scheme E) (k b : ℕ) : Silent A k b 0 := by
  intro v w _ _
  simp

def chain (A : Scheme E) (xs : List R) (z : R) : OpNet E :=
  xs.foldr (fun f Q => comm (normal A f) Q) (normal A z)

theorem chain_nil (A : Scheme E) (z : R) : chain A [] z = normal A z := rfl

theorem chain_cons (A : Scheme E) (f : R) (xs : List R) (z : R) :
    chain A (f::xs) z = comm (normal A f) (chain A xs z) := rfl

theorem chain_degree (A : Scheme E) (xs : List R) (z : R) :
    Degree A (xs.length+1) (chain A xs z) := by
  induction xs with
  | nil => exact deg_normal A z
  | cons f xs ih =>
    rw [chain_cons,List.length_cons,Nat.add_comm _ 1]
    exact (deg_normal A f).comm ih

def DisjointDepth (A : Scheme E) (d : ℕ) : Prop :=
  ∀ f g : R, Disjoint (tsupport fun x => eval x f) (tsupport fun x => eval x g) →
    Silent A d (d/2+1) (comm (normal A f) (normal A g))

theorem DisjointDepth.outside (hd : DisjointDepth A d) {z g : R} (xs : List R)
    (hg : Apart z g) (he : ∀ f ∈ xs, Apart f g) (hlen : l+xs.length=d) :
    Silent A l (d/2+1) (comm (chain A xs z) (normal A g)) := by
  induction xs generalizing l with
  | nil =>
    simp only [List.length_nil,add_zero] at hlen
    subst l
    exact hd z g hg.disjoint
  | cons f xs ih =>
    rw [List.length_cons] at hlen
    rw [chain_cons,jacobi]
    apply Silent.sub
    · exact (ih (l:=l+1) (fun u hu => he u (List.mem_cons_of_mem _ hu)) (by omega)).comm
        (deg_normal A f) rfl
    · exact (hd _ _ (he f List.mem_cons_self).disjoint).comm (chain_degree A xs z) hlen

/-- A smooth scalar mask adapted to two arbitrary positive radii. -/
def band (u : R) (r t : ℝ) : R :=
  ⟨fun x => Real.smoothTransition ((t^2 - (eval x u)^2)/(t^2-r^2)),
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((smooth u).pow 2)).div_const _),
    fun i x => congrArg (fun y : ℝ => Real.smoothTransition ((t^2 - y^2)/(t^2-r^2))) (periodic u i x)⟩

theorem band_on (u : R) {r t : ℝ} (hr : 0 < r) (ht : r < t)
    (x : Point) (hx : |eval x u| ≤ r) : eval x (band u r t) = 1 := by
  have h : 0 < t^2-r^2 := sub_pos.mpr (pow_lt_pow_left₀ ht hr.le (by decide))
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ h,one_mul]
  nlinarith [sq_abs (eval x u),sq_le_sq.mpr (by rwa [abs_of_pos hr] : |eval x u| ≤ |r|)]

theorem band_off (u : R) {r t : ℝ} (hr : 0 < r) (ht : r < t)
    (x : Point) (hx : t < |eval x u|) : eval x (band u r t) = 0 := by
  have h : 0 < t^2-r^2 := sub_pos.mpr (pow_lt_pow_left₀ ht hr.le (by decide))
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_le_iff₀ h,zero_mul]
  nlinarith [sq_abs (eval x u)]

#print axioms DisjointDepth.outside
#print axioms band_on
end ADM.Quantum.JetWard.Regulated
