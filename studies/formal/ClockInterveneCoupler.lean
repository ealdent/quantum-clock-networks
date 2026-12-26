import Formal.ClockInterveneReading

/-! A family of reversible energy-preserving couplers. They mix the two
single-excitation amplitudes of signed spins, and are defined and checked
on the entire nine-site space. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

structure Gate where
  op : Vector →ₗ[ℂ] Vector
  iso : ∀ f, StillGround.mass (op f) = StillGround.mass f
  conserve : ∀ f, device (op f) = op (device f)

def Gate.thenDo (g h : Gate) : Gate where
  op := h.op.comp g.op
  iso f := (h.iso _).trans (g.iso f)
  conserve f := (h.conserve _).trans (congrArg h.op (g.conserve f))

def Gate.id : Gate where
  op := LinearMap.id
  iso _ := rfl
  conserve _ := rfl

def spinGate (i : Site) (h : FreeSite i) : Gate where
  op := {
    toFun := spin i
    map_add' := by intros; funext x; simp [spin,S,mul_add]
    map_smul' := by intros; funext x; simp [spin,S]; ring }
  iso f := by
    change StillGround.mass (spin i f) = _
    rw [← ofReal_inj,← mass_eq,← mass_eq,spin_hermitian h,spin_self]
  conserve := spin_H h

def zz (i j : Site) (f : Vector) := dial i (dial j f)

def mixPair (i j : Site) (a b c : ℝ) (f : Vector) :=
  (a:ℂ) • spin i f + (b:ℂ) • spin j f +
    (c:ℂ) • (zz i j f - zz i j (spin i (spin j f)))

variable {i j : Site} (f g : Vector)

theorem zself : zz i j (zz i j f) = f := by
  funext x
  simp only [zz,dial]
  cases x i <;> cases x j <;> simp [sign]

theorem zfirst (ne : i ≠ j) : spin i (zz i j f) = -zz i j (spin i f) := by
  rw [zz,spin_dial,other_dial ne,zz]

theorem zsecond (ne : i ≠ j) : spin j (zz i j f) = -zz i j (spin j f) := by
  rw [zz,other_dial ne.symm,spin_dial]
  funext x
  simp [dial,zz]

theorem zherm : bracket f (zz i j g) = bracket (zz i j f) g := by
  unfold zz
  rw [dial_hermitian,dial_hermitian]
  have h : dial j (dial i f) = dial i (dial j f) := by
    funext x
    simp only [dial]
    ring
  rw [h]

theorem zenergy (hi : FreeSite i) (hj : FreeSite j) (ne : i ≠ j) :
    device (zz i j f) = zz i j (device f) + zz i j (spin i f) + zz i j (spin j f) := by
  simp only [zz,dial_H hi,dial_H hj,other_dial ne]
  funext x
  simp only [dial,Pi.add_apply]
  ring

theorem cycle_pair : spin j (spin i (spin j f)) = spin i f := by
  rw [show spin j (spin i (spin j f)) = spin i (spin j (spin j f)) from
    flip_commute polynomial j i _,spin_self]

theorem H_add : device (f + g) = device f + device g := by
  simpa using H_linear polynomial enabled 1 1 f g

theorem H_sub : device (f - g) = device f - device g := by
  simpa [sub_eq_add_neg] using H_linear polynomial enabled 1 (-1) f g

theorem H_scalar (z : ℂ) : device (z • f) = z • device f :=
  funext fun x => scale_device z f x

theorem conserved_pair (hi : FreeSite i) (hj : FreeSite j) (ne : i ≠ j) (a b c : ℝ) :
    device (mixPair i j a b c f) = mixPair i j a b c (device f) := by
  simp only [mixPair,H_add,H_scalar,H_sub,zenergy _ hi hj ne,spin_H hi,spin_H hj,
    spin_self,cycle_pair]
  congr 2
  abel

theorem bracket_plus (h : Vector) :
    bracket f (g+h) = bracket f g + bracket f h := by
  simp [bracket,mul_add,sum_add_distrib]

theorem bracket_minus (h : Vector) :
    bracket f (g-h) = bracket f g - bracket f h := by
  simp [bracket,mul_sub,sum_sub_distrib]

theorem bracket_scalar (z : ℂ) : bracket f (z • g) = z * bracket f g := by
  simp only [bracket,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_herm (hi : FreeSite i) (hj : FreeSite j) (ne : i ≠ j) (a b c : ℝ) :
    bracket f (mixPair i j a b c g) = bracket (mixPair i j a b c f) g := by
  have h : bracket f (zz i j (spin i (spin j g))) =
      bracket (zz i j (spin i (spin j f))) g := by
    rw [zherm,spin_hermitian hi,spin_hermitian hj,zfirst _ ne]
    have minus (u : Vector) : spin j (-u) = -spin j u := by funext x; simp [spin,S]
    rw [minus,zsecond _ ne,neg_neg,show spin j (spin i f) = spin i (spin j f)
      from flip_commute polynomial j i _]
  rw [← cross g]
  simp only [mixPair,bracket_plus,bracket_minus,bracket_scalar,map_add,map_sub,map_mul,
    conj_ofReal,cross]
  rw [spin_hermitian hi,spin_hermitian hj,h,zherm]

theorem pair_linear (i j : Site) (a b c : ℝ) (s t : ℂ) :
    mixPair i j a b c (s • f + t • g) =
      s • mixPair i j a b c f + t • mixPair i j a b c g := by
  funext x
  simp only [mixPair,spin,S,zz,dial,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

end ClockNetwork.Intervene.Relay
