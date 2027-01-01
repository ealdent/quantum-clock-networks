import MetricOperators

/-!
# Operator brackets on the complex domain of metric functionals

Equality of complex-linear maps is equivalent to the corresponding
identities on all real presentations. Degrees one and three detect the
normal-normal bracket. Degrees zero and two detect the mixed bracket.
A single atom suffices for the tangential bracket. The tests below only
use momenta of local observables as covectors.
-/

noncomputable section
namespace Wheeler

variable {Q L : Type}

/-- Complexification is faithful on these endomorphisms, including when
several polynomials present the same wave function. -/
theorem Domain.Preserves.comm_iff {x : Q → L → ℝ} {f g k : Poly L → Poly L}
    (hf : Domain.Preserves x f) (hg : Domain.Preserves x g) (hk : Domain.Preserves x k) :
    hf.op * hg.op - hg.op * hf.op = hk.op ↔
      ∀ q a, Poly.ev (x q) (f (g a)) - Poly.ev (x q) (g (f a)) = Poly.ev (x q) (k a) := by
  constructor
  · intro h q a
    have e := LinearMap.congr_fun h (Domain.wave x a (Poly.lit 0))
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Domain.Preserves.op_wave] at e
    have r := congrArg (fun p : Domain.Wave x => (p.val q).re) e
    change (Domain.amp x _ _ q - Domain.amp x _ _ q).re = (Domain.amp x _ _ q).re at r
    simpa [Domain.amp] using r
  · intro h
    apply LinearMap.ext
    intro p
    obtain ⟨a, b, rfl⟩ := Domain.cases x p
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Domain.Preserves.op_wave]
    apply Subtype.ext
    funext q
    change Domain.amp x (f (g a)) (f (g b)) q - Domain.amp x (g (f a)) (g (f b)) q =
      Domain.amp x (k a) (k b) q
    apply Complex.ext <;> simp [Domain.amp, h]

private theorem shift_left {A : Type} [Ring A] [Algebra ℂ A] (x y z : A) :
    (-Complex.I • x) * y - y * (-Complex.I • x) = Complex.I • z ↔ y * x - x * y = z := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_smul, ← smul_neg,
    neg_sub, smul_right_inj Complex.I_ne_zero]

private theorem shift_both {A : Type} [Ring A] [Algebra ℂ A] (x y z : A) :
    (-Complex.I • x) * (-Complex.I • y) - (-Complex.I • y) * (-Complex.I • x) =
      Complex.I • (-Complex.I • z) ↔ y * x - x * y = z := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, neg_one_smul, neg_sub_neg]

namespace Calculus
variable {V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  {C : Calculus Q L V P}

/-- The factors of i cancel. The remaining tests are the mixed
potential-kinetic term and the cyclic derivative of the symbol. -/
theorem HH_iff (loc : C.Locality) (n m : C.Normal) (s : C.Shift) :
    H loc n * H loc m - H loc m * H loc n = Complex.I • D s ↔
      ∀ q, (∀ a, 2 * (C.pair (C.momentum q n.U) (m.A q (C.momentum q a)) -
        C.pair (C.momentum q m.U) (n.A q (C.momentum q a))) =
        C.pair (C.momentum q a) (s.X q)) ∧
      ∀ a b c, n.cyclic m q a b c = m.cyclic n q a b c := by
  rw [D, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, H, H,
    Domain.Preserves.comm_iff]
  refine forall_congr' fun q => ?_
  rw [Poly.HH_iff (n.symmetric q) (m.symmetric q), n.triple_iff]
  simp only [Poly.CrossAt, (n.sym q).on_atom, (m.sym q).on_atom, s.value]

/-- Pointwise interchange of the two symbols suffices. The output
vector may depend on the metric. -/
theorem HH (loc : C.Locality) (n m : C.Normal) (s : C.Shift)
    (hkin : ∀ q a b c, n.dA q (m.A q (C.momentum q a)) (C.momentum q b) (C.momentum q c) =
      m.dA q (n.A q (C.momentum q a)) (C.momentum q b) (C.momentum q c))
    (hcross : ∀ q a, 2 * (C.pair (C.momentum q n.U) (m.A q (C.momentum q a)) -
        C.pair (C.momentum q m.U) (n.A q (C.momentum q a))) =
        C.pair (C.momentum q a) (s.X q)) :
    H loc n * H loc m - H loc m * H loc n = Complex.I • D s := by
  refine (HH_iff loc n m s).mpr fun q => ⟨hcross q, fun a b c => ?_⟩
  simp only [Normal.cyclic, hkin]

/-- Transport of both the potential and the kinetic symbol is necessary
and sufficient for the mixed commutator. -/
theorem DH_iff (loc : C.Locality) (s : C.Shift) (n h : C.Normal) :
    D s * H loc n - H loc n * D s = Complex.I • H loc h ↔
    ∀ q, C.pair (C.momentum q n.U) (s.X q) = -C.value q h.U ∧
    ∀ a b, n.dA q (s.X q) (C.momentum q a) (C.momentum q b) -
      C.pair (C.momentum q a) (s.dX q (n.A q (C.momentum q b))) -
      C.pair (C.momentum q b) (s.dX q (n.A q (C.momentum q a))) =
      -C.pair (C.momentum q a) (h.A q (C.momentum q b)) := by
  refine (shift_left s.preserve.op (H loc n) (H loc h)).trans ?_
  rw [H, H, Domain.Preserves.comm_iff]
  refine forall_congr' fun q => ?_
  rw [← s.lie_iff, ← s.value, ← Poly.delta_H_iff]
  refine forall_congr' fun a => ?_
  constructor <;> intro e <;> linear_combination -e

theorem DH (loc : C.Locality) (s : C.Shift) (n h : C.Normal)
    (hkin : ∀ q a b, n.dA q (s.X q) (C.momentum q a) (C.momentum q b) -
      C.pair (C.momentum q a) (s.dX q (n.A q (C.momentum q b))) -
      C.pair (C.momentum q b) (s.dX q (n.A q (C.momentum q a))) =
      -C.pair (C.momentum q a) (h.A q (C.momentum q b)))
    (hpot : ∀ q, C.pair (C.momentum q n.U) (s.X q) = -C.value q h.U) :
    D s * H loc n - H loc n * D s = Complex.I • H loc h :=
  (DH_iff loc s n h).mpr fun q => ⟨hpot q, hkin q⟩

/-- Only the part of the vector bracket seen by the local momenta
can be inferred from equality on the wave domain. -/
theorem DD_iff (x y z : C.Shift) :
    D x * D y - D y * D x = Complex.I • D z ↔
    ∀ q a, C.pair (C.momentum q a) (x.dX q (y.X q) - y.dX q (x.X q)) =
      C.pair (C.momentum q a) (z.X q) := by
  refine (shift_both x.preserve.op y.preserve.op z.preserve.op).trans ?_
  rw [Domain.Preserves.comm_iff]
  refine forall_congr' fun q => ?_
  rw [Poly.delta_delta_iff, x.bracket_iff]

theorem DD (x y z : C.Shift)
    (he : ∀ q, x.dX q (y.X q) - y.dX q (x.X q) = z.X q) :
    D x * D y - D y * D x = Complex.I • D z :=
  (DD_iff x y z).mpr fun q a => congrArg (C.pair (C.momentum q a)) (he q)

#print axioms Domain.Preserves.comm_iff
#print axioms HH_iff
#print axioms HH
#print axioms DH_iff
#print axioms DH
#print axioms DD_iff
#print axioms DD

end Calculus
end Wheeler
