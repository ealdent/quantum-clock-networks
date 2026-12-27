import Formal.RingSixShadow
import Formal.RingGram

/-!
Finite complex squared norms in the field of sequences. A finite sum of
squared moduli cannot hide a larger term. A nonzero standard part of the
sum detects at least one nonzero standard part of its entries.
-/
noncomputable section
namespace RingSix
open Filter
open scoped ComplexConjugate

def seq : (ℕ → ℂ) →+* K where
  toFun := fun f => (↑f : K)
  map_zero' := Germ.coe_zero
  map_one' := Germ.coe_one
  map_add' := Germ.coe_add
  map_mul' := Germ.coe_mul

theorem seq_onto (x : K) : ∃ f, seq f = x := by
  induction x using Germ.inductionOn with
  | h f => exact ⟨f,rfl⟩

theorem seq_sum {I : Type*} [Fintype I] (f : ℕ → I → ℂ) :
    seq (fun n => ∑ i, f n i) = ∑ i, seq (fun n => f n i) := by
  rw [← map_sum]
  exact congrArg seq (funext fun n => (Finset.sum_apply n Finset.univ (fun i n => f n i)).symm)

theorem seq_prod {I : Type*} [Fintype I] (f : ℕ → I → ℂ) :
    seq (fun n => ∏ i, f n i) = ∏ i, seq (fun n => f n i) := by
  rw [← map_prod]
  exact congrArg seq (funext fun n => (Finset.prod_apply n Finset.univ (fun i n => f n i)).symm)

theorem seq_mul (f g : ℕ → ℂ) :
    seq (fun n => f n * g n) = seq f * seq g := map_mul seq f g

theorem seq_eq {f g : ℕ → ℂ} (p : ∀ n, f n = g n) : seq f = seq g := congrArg seq (funext p)

def cj : K →+* K where
  toFun := Germ.map (conj : ℂ → ℂ)
  map_zero' := by change seq (fun _ => conj 0) = 0; simp; rfl
  map_one' := by change seq (fun _ => conj 1) = 1; simp; rfl
  map_add' := by
    intro x y
    induction x,y using Germ.inductionOn₂ with
    | h f g =>
      change seq (fun n => conj (f n+g n)) = seq (fun n => conj (f n)) + seq (fun n => conj (g n))
      rw [← map_add]
      exact seq_eq (fun n => map_add _ _ _)
  map_mul' := by
    intro x y
    induction x,y using Germ.inductionOn₂ with
    | h f g =>
      change seq (fun n => conj (f n*g n)) = seq (fun n => conj (f n)) * seq (fun n => conj (g n))
      rw [← map_mul]
      exact seq_eq (fun n => map_mul _ _ _)

theorem seq_conj (f : ℕ → ℂ) : seq (fun n => conj (f n)) = cj (seq f) := rfl

theorem Lim.cj {x : K} {a : ℂ} (p : Lim x a) : Lim (RingSix.cj x) (conj a) := by
  induction x using Germ.inductionOn with
  | h f => exact lim_seq.mpr (Complex.continuous_conj.continuousAt.tendsto.comp (lim_seq.mp p))

theorem Bdd.cj {x : K} (p : Bdd x) : Bdd (RingSix.cj x) := p.lim.cj.bdd

def mag (x : K) := cj x*x
def mass {I : Type*} [Fintype I] (v : I → K) := ∑ i, mag (v i)

theorem sh_mag {x : K} (p : Bdd x) : sh (mag x) = ↑(‖sh x‖^2) := by
  rw [mag,sh_mul p.cj p,p.lim.cj.sh,RingGram.star_square]

variable {I : Type*} [Fintype I] {v : I → K}

theorem seq_mass (f : ℕ → I → ℂ) :
    seq (fun n => ↑(RingTensor.sq (f n))) = mass (fun i => seq (fun n => f n i)) := by
  simp only [RingTensor.sq,Complex.ofReal_sum,← RingGram.star_square,seq_sum,seq_mul,seq_conj,mag,mass]

theorem bdd_mass (p : ∀ i, Bdd (v i)) : Bdd (mass v) :=
  Bdd.sum fun i _ => (p i).cj.mul (p i)

theorem sh_mass (p : ∀ i, Bdd (v i)) : sh (mass v) = ↑(RingTensor.sq (fun i => sh (v i))) := by
  rw [mass,sh_sum (f := fun i => mag (v i)) (fun i _ => (p i).cj.mul (p i))]
  simp only [sh_mag (p _),RingTensor.sq,Complex.ofReal_sum]

theorem mass_ne {f : I → ℂ} (h : ∃ i, f i ≠ 0) : RingTensor.sq f ≠ 0 := by
  obtain ⟨i,e⟩ := h
  intro n
  exact e (by simpa using (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg ‖f i‖)).mp n i (Finset.mem_univ _))

theorem strong_mass (p : ∀ i, Bdd (v i)) : Strong (mass v) ↔ ∃ i, Strong (v i) := by
  rw [← (bdd_mass p).sh_ne,sh_mass p,Complex.ofReal_ne_zero]
  simp only [← (p _).sh_ne]
  constructor
  · by_contra! h
    obtain ⟨n,u⟩ := h
    exact n (by simp [RingTensor.sq,u])
  exact mass_ne

theorem mag_mul (x y : K) : mag (x*y) = mag x*mag y := by unfold mag; rw [map_mul]; ring
theorem mag_ne {x : K} (p : x ≠ 0) : mag x ≠ 0 :=
  mul_ne_zero ((map_ne_zero cj).mpr p) p

theorem mass_div (v : I → K) (a : K) : mass (fun i => v i / a) = mass v / mag a := by
  simp only [mass,mag,map_div₀,div_mul_div_comm,Finset.sum_div]

theorem mag_reflect {x : K} (p : Bdd (mag x)) : Bdd x := by
  rcases bdd_or_inv x with q|q
  · exact q
  by_cases n : x = 0
  · exact n ▸ bdd_zero
  have d := p.mul q.cj
  unfold mag at d
  rw [mul_right_comm,← map_mul,mul_inv_cancel₀ n,map_one,one_mul] at d
  exact d

theorem mass_bdd [Nonempty I] (p : Bdd (mass v)) : ∀ i, Bdd (v i) := by
  obtain ⟨m,h⟩ := scale_pick v
  by_cases z : v m = 0
  · intro i
    exact (h i).bdd (z ▸ bdd_zero)
  have k : Strong (mass v / mag (v m)) := by
    rw [← mass_div]
    exact (strong_mass (fun i => (h i).div)).mpr ⟨m,by rw [div_self z]; exact strong_one⟩
  have x := p.div k
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (left_ne_zero_of_mul
    (show mass v * (mag (v m))⁻¹ ≠ 0 by rw [← div_eq_mul_inv]; exact k.ne))] at x
  exact fun i => (h i).bdd (mag_reflect x)

theorem mass_order [Nonempty I] {e : K} (n : e ≠ 0) (h : mass v = mag e) :
    (∀ i, v i ≼ₛ e) ∧ ∃ i, v i ≍ₛ e := by
  have k : Strong (mass (fun i => v i / e)) := by rw [mass_div,h,div_self (mag_ne n)]; exact strong_one
  have b := mass_bdd k.bdd
  obtain ⟨i,p⟩ := (strong_mass b).mp k
  exact ⟨fun j => below_of_div (b j) n, i,_,p,(mul_div_cancel₀ _ n).symm⟩

theorem seq_unit {f : ℕ → ℂ} {a : ℝ} (p : 0 < a) (q : ∀ n, a ≤ ‖f n‖) (b : Bdd (seq f)) :
    Strong (seq f) := by
  apply b.cases.resolve_left
  intro t
  have k := ge_of_tendsto ((lim_seq (f := f)).mp t).norm (Eventually.of_forall q)
  exact p.not_ge (by simpa using k)

end RingSix
