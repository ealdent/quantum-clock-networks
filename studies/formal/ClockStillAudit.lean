import Formal.ClockStillGround

/-!
A local coherence test for an always-enabled bit. Probabilities for a
forgotten read add over the two *unnormalized* outcome vectors. The
test also applies to mixed states via their density matrix entries.
-/
noncomputable section
namespace ClockNetwork.StillAudit
open StillGround ComplexConjugate Finset

variable {I : Type}

abbrev Kernel (I : Type) := Cube I → Cube I → ℂ

def density (f : Ket I) : Kernel I := fun x y => f x * conj (f y)
def post (q : I) (b : Bool) (f : Ket I) : Ket I := fun x => if x q = b then f x else 0
def dephase (q : I) (ρ : Kernel I) : Kernel I := fun x y => if x q = y q then ρ x y else 0

theorem discarded (q : I) (f : Ket I) :
    dephase q (density f) = density (post q false f) + density (post q true f) := by
  funext x y
  cases ex : x q <;> cases ey : y q <;> simp [density, dephase, post, ex, ey]

variable [DecidableEq I] (φ : Cube I → Bool) (guard : I → Cube I → Bool) (q : I)

def probe (f : Ket I) : Ket I := fun x => (f x + S φ q f x)/2

theorem probe_projector (f : Ket I) : probe φ q (probe φ q f) = probe φ q f := by
  funext x
  have h : S φ q (probe φ q f) x = (S φ q f x + S φ q (S φ q f) x)/2 := by
    simp only [probe, S]
    ring
  rw [probe, h, flip_involutive, probe]
  ring

theorem other_terms (f : Ket I) (b : Bool) (i : I) (hi : i ≠ q) :
    P φ guard i (post q b f) = post q b (P φ guard i f) := by
  funext x
  have e : StillGround.flip i x q = x q := by simp [StillGround.flip, hi.symm]
  by_cases h : x q = b <;> simp [P, G, S, post, e, h]

variable [Fintype I]

def traceRe (ρ : Kernel I) : ℝ := ∑ x, (ρ x x).re

/-- Born expectation of the plus projector. Only pairs differing at q enter. -/
def pass (ρ : Kernel I) : ℝ :=
  (traceRe ρ + ∑ x, (phase φ q x * ρ (StillGround.flip q x) x).re) / 2

theorem trace_density (f : Ket I) : traceRe (density f) = mass f := by
  simp only [traceRe, density, mass]
  apply sum_congr rfl
  intro x _
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem probe_hermitian (f g : Ket I) : bracket f (probe φ q g) = bracket (probe φ q f) g := by
  let allOn : I → Cube I → Bool := fun _ _ => true
  have e := guarded_hermitian φ allOn q f g (fun _ _ => rfl)
  simp only [G, allOn, if_true, bracket] at e
  simp only [bracket, probe, map_div₀, map_add, map_ofNat, mul_div_assoc',
    div_mul_eq_mul_div, mul_add, add_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [e]

theorem born (f : Ket I) : pass φ q (density f) = mass (probe φ q f) := by
  rw [← Complex.ofReal_re (mass _), ← mass_eq, ← probe_hermitian φ q f (probe φ q f),
      probe_projector, pass, trace_density]
  have e : bracket f (probe φ q f) =
      (bracket f f + ∑ x, phase φ q x * density f (StillGround.flip q x) x)/2 := by
    simp only [bracket, probe, S, density, mul_div_assoc', mul_add]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro x _
    ring
  rw [e, mass_eq]
  simp [Complex.re_sum]

theorem incoherent (ρ : Kernel I) (h : ∀ x, ρ (StillGround.flip q x) x = 0) :
    pass φ q ρ = traceRe ρ / 2 := by
  simp [pass, h]

theorem diagonal_pass (ρ : Kernel I) (hd : ∀ x y, x ≠ y → ρ x y = 0) (hn : traceRe ρ = 1) :
    pass φ q ρ = 1 / 2 := by
  rw [incoherent, hn]
  intro x
  apply hd
  intro e
  have hx := congrFun e q
  cases h : x q <;> simp [StillGround.flip, h] at hx

theorem dephase_pass (ρ : Kernel I) :
    pass φ q (dephase q ρ) = traceRe ρ / 2 := by
  rw [incoherent]
  · simp [traceRe, dephase]
  · intro x
    cases h : x q <;> simp [StillGround.flip, dephase, h]

theorem selected_pass (f : Ket I) (b : Bool) :
    pass φ q (density (post q b f)) = mass (post q b f) / 2 := by
  rw [incoherent, trace_density]
  intro x
  have e : StillGround.flip q x q = !(x q) := by simp [StillGround.flip]
  cases b <;> cases ex : x q <;> simp [density, post, e, ex]

theorem discard_pass (f : Ket I) (hn : mass f = 1) :
    pass φ q (dephase q (density f)) = 1 / 2 := by
  rw [dephase_pass, trace_density, hn]

/-- Only coherence across the chosen bit can change the score. -/
theorem coherence_bound (ρ : Kernel I) :
    |pass φ q ρ - traceRe ρ / 2| ≤ (∑ x, ‖ρ (StillGround.flip q x) x‖) / 2 := by
  have h (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]
  unfold pass
  rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  apply (Complex.abs_re_le_norm _).trans
  simp [phase, h]

theorem ground_flip (f : Ket I) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) : S φ q f = f := by
  have hp := (frustration_free φ guard f hs).mp ((kernel_energy φ guard f hs).mp hf) q
  funext x
  symm
  simpa [P, G, hq, sub_eq_zero] using congrFun hp x

theorem ground_pass (f : Ket I) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) (hn : mass f = 1) : pass φ q (density f) = 1 := by
  have h : probe φ q f = f := by
    funext x
    rw [probe, ground_flip φ guard q f hs hq hf]
    ring
  rw [born, h, hn]

/-- All other penalties still annihilate a selected branch. At q the
rejected component of either branch is exactly its deviation from f/2. -/
theorem H_post (f : Ket I) (b : Bool) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) (x : Cube I) :
    H φ guard (post q b f) x = post q b f x - f x/2 := by
  have hp := (frustration_free φ guard f hs).mp ((kernel_energy φ guard f hs).mp hf)
  have e : S φ q (post q b f) x = f x - post q b f x := by
    have hz : phase φ q x * f (StillGround.flip q x) = f x :=
      congrFun (ground_flip φ guard q f hs hq hf) x
    have hflip : StillGround.flip q x q = !(x q) := by simp [StillGround.flip]
    cases b <;> cases ex : x q <;> simp [S, post, hflip, ex, hz]
  rw [H, sum_eq_single q]
  · simp only [P, G, hq, if_true, e]
    ring
  · intro i _ hi
    rw [other_terms φ guard q f b i hi, hp]
    simp [post]
  · simp

theorem bracket_post (f g : Ket I) (b : Bool) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) :
    bracket g (H φ guard (post q b f)) = bracket g (post q b f) - bracket g f / 2 := by
  simp only [bracket, H_post φ guard q f b hs hq hf, mul_sub, mul_div_assoc',
    Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Compressing either read effect to the whole kernel gives half the identity. -/
theorem compression (f g : Ket I) (b : Bool) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) (hg : H φ guard g = 0) :
    bracket g (post q b f) = bracket g f / 2 := by
  apply sub_eq_zero.mp
  rw [← bracket_post φ guard q f g b hs hq hf, hermitian_H φ guard _ _ hs, hg]
  simp [bracket]

theorem same_branch (f : Ket I) (b : Bool) :
    bracket f (post q b f) = bracket (post q b f) (post q b f) ∧
    bracket (post q b f) f = bracket (post q b f) (post q b f) := by
  constructor <;> apply sum_congr rfl <;> intro x _ <;>
    by_cases h : x q = b <;> simp [post, h]

theorem unbiased (f : Ket I) (b : Bool) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) (hn : mass f = 1) : mass (post q b f) = 1/2 := by
  have e := compression φ guard q f f b hs hq hf hf
  rw [(same_branch q f b).1, mass_eq, mass_eq, hn] at e
  exact_mod_cast e

theorem branch_energy (f : Ket I) (b : Bool) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) (hn : mass f = 1) : energy φ guard (post q b f) = 1/4 := by
  rw [energy, bracket_post φ guard q f _ b hs hq hf, (same_branch q f b).2, mass_eq,
    unbiased φ guard q f b hs hq hf hn]
  norm_num

theorem discard_energy (f : Ket I) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) (hn : mass f = 1) :
    energy φ guard (post q false f) + energy φ guard (post q true f) = 1/2 := by
  rw [branch_energy φ guard q f false hs hq hf hn, branch_energy φ guard q f true hs hq hf hn]
  norm_num

/-- For either branch the excitation lives entirely at eigenvalue one.
The remaining vector f/2 is exactly in the kernel. -/
theorem sharp_excitation (f : Ket I) (b : Bool) (hs : Stable guard)
    (hq : ∀ x, guard q x = true) (hf : H φ guard f = 0) :
    H φ guard (H φ guard (post q b f)) = H φ guard (post q b f) := by
  have e : H φ guard (post q b f) = (1:ℂ) • post q b f + (-(1/2):ℂ) • f := by
    funext x
    rw [H_post φ guard q f b hs hq hf]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  conv_lhs => rw [e, H_linear, hf]
  simp

theorem rejected_mass (f : Ket I) (b : Bool) (hs : Stable guard) (hq : ∀ x, guard q x = true)
    (hf : H φ guard f = 0) (hn : mass f = 1) :
    mass (H φ guard (post q b f)) = 1/4 := by
  rw [← Complex.ofReal_re (mass _), ← mass_eq, ← hermitian_H φ guard (post q b f) _ hs,
    sharp_excitation φ guard q f b hs hq hf]
  exact branch_energy φ guard q f b hs hq hf hn

end ClockNetwork.StillAudit
