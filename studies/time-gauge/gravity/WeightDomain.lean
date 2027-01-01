import WeightDomainEval

/-! # Unital multiplicative and conjugation-preserving evaluation

The ambient waves are a submodule of functions. Pointwise product and
conjugation are constructed explicitly, with unit the existing HJ seed.
The evaluation identities hold for arbitrary waves in the restricted
domain, independently of all their presentations.
-/
noncomputable section
namespace ADM.Quantum.Weight
open Wheeler HJ
open Wheeler.Poly (Uses ev)
open scoped ComplexConjugate
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 190000

private def realPart (a b c d : Poly L) : Poly L :=
  .add (.mul a c) (.mul (.lit (-1)) (.mul b d))

private def imagPart (a b c d : Poly L) : Poly L :=
  .add (.mul a d) (.mul b c)

private theorem times (r : L → ℝ) (a b c d : Poly L) :
    (ev r (realPart a b c d) : ℂ) + Complex.I * ev r (imagPart a b c d) =
      ((ev r a : ℂ) + Complex.I * ev r b) * ((ev r c : ℂ) + Complex.I * ev r d) := by
  apply Complex.ext <;> simp [realPart,imagPart,Complex.mul_re,Complex.mul_im]
  ring

private theorem conjugate (r : L → ℝ) (a b : Poly L) :
    (ev r a : ℂ) + Complex.I * ev r (.mul (.lit (-1)) b) =
      conj ((ev r a : ℂ) + Complex.I * ev r b) := by
  simp

def waveMul (p q : Wave) : Wave :=
  ⟨fun z => p.val z * q.val z, by
    obtain ⟨a,b,rfl⟩ := Domain.cases _ p
    obtain ⟨c,d,rfl⟩ := Domain.cases _ q
    exact ⟨realPart a b c d,imagPart a b c d,
      funext fun z => times (region.calculus.value z) a b c d⟩⟩

def waveConj (p : Wave) : Wave :=
  ⟨fun z => conj (p.val z), by
    obtain ⟨a,b,rfl⟩ := Domain.cases _ p
    exact ⟨a,.mul (.lit (-1)) b,funext fun z => conjugate (region.calculus.value z) a b⟩⟩

@[simp] theorem waveMul_apply (p q : Wave) (z : Q) :
    (waveMul p q).val z = p.val z * q.val z := rfl

@[simp] theorem waveConj_apply (p : Wave) (z : Q) :
    (waveConj p).val z = conj (p.val z) := rfl

@[simp] theorem waveMul_seed (p : Wave) : waveMul p seed = p :=
  Subtype.ext (funext fun z => by rw [waveMul_apply,seed_apply,mul_one])

theorem waveMul_comm (p q : Wave) : waveMul p q = waveMul q p :=
  Subtype.ext (funext fun z => mul_comm (p.val z) (q.val z))

theorem waveMul_assoc (p q t : Wave) : waveMul (waveMul p q) t = waveMul p (waveMul q t) :=
  Subtype.ext (funext fun z => mul_assoc (p.val z) (q.val z) (t.val z))

theorem waveMul_atom (a : L) (p : Wave) : waveMul (atom a) p = mult a p :=
  Subtype.ext (funext fun z => by rw [waveMul_apply,atom_apply,mult_apply])

@[simp] theorem waveConj_conj (p : Wave) : waveConj (waveConj p) = p :=
  Subtype.ext (funext fun z => by simp)

theorem waveConj_mul (p q : Wave) : waveConj (waveMul p q) = waveMul (waveConj p) (waveConj q) :=
  Subtype.ext (funext fun z => map_mul (starRingEnd ℂ) (p.val z) (q.val z))

private theorem waveMul_pair (a b c d : Poly L) :
    waveMul (Domain.wave region.calculus.value a b) (Domain.wave region.calculus.value c d) =
      Domain.wave region.calculus.value (realPart a b c d) (imagPart a b c d) :=
  Subtype.ext (funext fun z => (times (region.calculus.value z) a b c d).symm)

private theorem waveConj_pair (a b : Poly L) :
    waveConj (Domain.wave region.calculus.value a b) =
      Domain.wave region.calculus.value a (.mul (.lit (-1)) b) :=
  Subtype.ext (funext fun z => (conjugate (region.calculus.value z) a b).symm)

variable {G : L → Prop} {r : L → ℝ} (h : Consistent G r) {p q : Wave}

theorem waveMul_mem (hp : p ∈ domain G) (hq : q ∈ domain G) : waveMul p q ∈ domain G := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hp
  obtain ⟨c,d,hc,hd,rfl⟩ := hq
  rw [waveMul_pair]
  exact wave_mem ⟨⟨ha,hc⟩,trivial,hb,hd⟩ ⟨⟨ha,hd⟩,hb,hc⟩

theorem waveConj_mem (hp : p ∈ domain G) : waveConj p ∈ domain G := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hp
  rw [waveConj_pair]
  exact wave_mem ha ⟨trivial,hb⟩

theorem evalAt_mul (hp : p ∈ domain G) (hq : q ∈ domain G) :
    evalAt h ⟨waveMul p q,waveMul_mem hp hq⟩ =
      evalAt h ⟨p,hp⟩ * evalAt h ⟨q,hq⟩ := by
  obtain ⟨a,b,ha,hb,e⟩ := mem_domain.mp hp
  obtain ⟨c,d,hc,hd,f⟩ := mem_domain.mp hq
  rw [evalAt_apply h ⟨p,hp⟩ ha hb e,evalAt_apply h ⟨q,hq⟩ hc hd f,
    evalAt_apply h _ (a := realPart a b c d) (b := imagPart a b c d)
      ⟨⟨ha,hc⟩,trivial,hb,hd⟩ ⟨⟨ha,hd⟩,hb,hc⟩ (by change waveMul p q = _; rw [e,f,waveMul_pair])]
  exact times r a b c d

theorem evalAt_conj (hp : p ∈ domain G) :
    evalAt h ⟨waveConj p,waveConj_mem hp⟩ = conj (evalAt h ⟨p,hp⟩) := by
  obtain ⟨a,b,ha,hb,e⟩ := mem_domain.mp hp
  rw [evalAt_apply h ⟨p,hp⟩ ha hb e,evalAt_apply h _ ha (b := .mul (.lit (-1)) b)
    ⟨trivial,hb⟩ (by change waveConj p = _; rw [e,waveConj_pair])]
  exact conjugate r a b

theorem evalAt_square (hp : p ∈ domain G) :
    evalAt h ⟨waveMul (waveConj p) p,waveMul_mem (waveConj_mem hp) hp⟩ =
      ((‖evalAt h ⟨p,hp⟩‖^2 : ℝ) : ℂ) := by
  rw [evalAt_mul h (waveConj_mem hp) hp,evalAt_conj h hp,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem evalAt_positive (hp : p ∈ domain G) :
    0 ≤ (evalAt h ⟨waveMul (waveConj p) p,waveMul_mem (waveConj_mem hp) hp⟩).re := by
  rw [evalAt_square h hp,Complex.ofReal_re]
  exact sq_nonneg _

#print axioms waveMul
#print axioms waveConj
#print axioms waveMul_seed
#print axioms waveMul_comm
#print axioms waveMul_assoc
#print axioms waveMul_atom
#print axioms waveConj_conj
#print axioms waveConj_mul
#print axioms waveMul_mem
#print axioms waveConj_mem
#print axioms evalAt_mul
#print axioms evalAt_conj
#print axioms evalAt_square
#print axioms evalAt_positive
end ADM.Quantum.Weight
