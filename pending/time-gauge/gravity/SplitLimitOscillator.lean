import SplitLimitLabels

/-!
A coefficient theorem for external polynomial labels. A second construction
can supply the complex polynomials directly. It suffices to check their
values at real canonical coordinates, even for oscillator variables.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {σ τ κ α : Type}

theorem Tree.label_limit [Fintype κ] [DecidableEq κ] [Fintype σ]
    {l : Filter α} {m : α → ℕ} (t : Tree κ)
    (x : κ × Bool → R) (v : σ → κ × Bool → R) (hm : Tendsto m l atTop)
    {A : τ → MvPolynomial σ ℂ} {B : σ → MvPolynomial τ ℂ}
    (hAB : ∀ i, Labels.subst B (A i) = MvPolynomial.X i)
    {P : α → MvPolynomial τ ℂ} {Q : MvPolynomial τ ℂ}
    (hP : ∀ᶠ n in l, ∀ z, MvPolynomial.eval
      (fun i => MvPolynomial.eval (Labels.onReal z) (A i)) (P n) =
        (t.grid (m n) (restrict (m n) (probe x v z)) : ℂ))
    (hQ : ∀ z, MvPolynomial.eval
      (fun i => MvPolynomial.eval (Labels.onReal z) (A i)) Q =
        (t.continuum (probe x v z) : ℂ))
    (d : τ →₀ ℕ) :
    Tendsto (fun n => MvPolynomial.coeff d (P n)) l (𝓝 (MvPolynomial.coeff d Q)) := by
  obtain ⟨p,q,hp,hq⟩ := t.probe_polys x v
  have he : Q = MvPolynomial.aeval B q :=
    Labels.identify hAB (fun z => by rw [hQ, hq])
  rw [he]
  have ht := t.complex_coeff_limit x v hm (P := fun n => p (m n))
    (Eventually.of_forall fun n => hp (m n)) hq B d
  refine ht.congr' ?_
  filter_upwards [hP] with n hn
  have hs : P n = MvPolynomial.aeval B (p (m n)) :=
    Labels.identify hAB (fun z => by rw [hn, hp])
  exact congrArg (MvPolynomial.coeff d) hs.symm

namespace Labels
open MvPolynomial

def scale : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- For one external real Fourier component use two formal variables.
`false` is the annihilation label, `true` the creation label. -/
def oscillator (a : σ × Bool) : MvPolynomial (σ × Bool) ℂ :=
  C scale * (X (a.1,false) +
    (if a.2 then -C Complex.I else C Complex.I) * X (a.1,true))

/-- The inverse sends the two real coordinates to Q and P, respectively. -/
def canonical (a : σ × Bool) : MvPolynomial (σ × Bool) ℂ :=
  if a.2 then -C Complex.I * C scale * (X (a.1,false) - X (a.1,true))
  else C scale * (X (a.1,false) + X (a.1,true))

theorem scale_rule :
    (2 : MvPolynomial σ ℂ) * C scale ^ 2 = 1 := by
  have he : (2 : ℂ) * scale^2 = 1 := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [scale, inv_pow, hs]
    norm_num
  simpa only [map_mul, map_pow, map_ofNat, map_one] using
    congrArg (C : ℂ →+* MvPolynomial σ ℂ) he

theorem imaginary_rule : (C Complex.I : MvPolynomial σ ℂ)^2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private theorem simplify_labels (a b : MvPolynomial σ ℂ) :
    C scale * (C scale * (a+b) +
      C Complex.I * (-C Complex.I * C scale * (a-b))) = a := by
  calc
    _ = (2 * C scale ^ 2) * a +
        ((C Complex.I)^2 + 1) * C scale ^ 2 * (b-a) := by ring
    _ = a := by rw [scale_rule, imaginary_rule]; ring

theorem oscillator_inverse (j : σ × Bool) : subst canonical (oscillator j) = X j := by
  obtain ⟨i,b⟩ := j
  cases b with
  | false =>
    simp only [oscillator, Bool.false_eq_true, if_false, map_mul, map_add, subst_C, subst_X,
      canonical, if_true]
    exact simplify_labels _ _
  | true =>
    simp only [oscillator, Bool.false_eq_true, if_false, map_mul, map_add, map_neg, subst_C,
      subst_X, canonical, if_true]
    exact (show _ = _ by ring).trans
      (simplify_labels (X (i,true) : MvPolynomial (σ × Bool) ℂ) (X (i,false)))

end Labels

#print axioms Tree.label_limit
#print axioms Labels.scale_rule
#print axioms Labels.imaginary_rule
#print axioms Labels.oscillator_inverse

end ADM.SplitLimit
