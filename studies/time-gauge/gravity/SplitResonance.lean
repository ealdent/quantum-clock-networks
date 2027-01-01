import SplitScalarHessian

/-!
# The scalar Hessian is not a local contact term

A finite-order local operator applied to the nth power of a multiplier
vanishing at zero vanishes there for large enough n. The separated
scalar Hessian stays strictly positive on every such power of a
suitable multiplier. This proof applies to every actual point
separation on the periodic cover.
-/

noncomputable section
namespace ADM.Quantum.Resonance
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

private theorem mult_inc (s h : R) :
    Contact.fieldMult J s (inc h) = inc (s * h) := by
  funext k
  rcases k with _ | ⟨i,j⟩ <;> simp [Contact.fieldMult_apply, inc, pack]

private theorem local_power (s : R) (hs : eval 0 s = 0) (n : ℕ)
    (T : Module.End ℝ (Fields J))
    (hn : (Contact.delta (Contact.fieldMult J s) (Contact.fieldMult J s))^[n] T = 0) :
    eval 0 (T (inc (s ^ n)) none) = 0 := by
  induction n generalizing T with
  | zero =>
    change T = 0 at hn
    rw [hn, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  | succ n ih =>
    have h := ih (Contact.delta (Contact.fieldMult J s) (Contact.fieldMult J s) T) hn
    rw [Contact.delta_apply, LinearMap.sub_apply, LinearMap.comp_apply, mult_inc,
      ← pow_succ', LinearMap.comp_apply, Pi.sub_apply, map_sub, Contact.fieldMult_apply,
      map_mul, hs, zero_mul, sub_zero] at h
    exact h

/-- The existence of a separating periodic function suffices. Squaring
its centered value prevents cancellation with the opposite translate. -/
theorem positive_probe (e : Point) (hd : Distinct 0 e) :
    ∃ s : R, eval 0 s = 0 ∧ ∀ n : ℕ, 0 < eval 0 (response e (s ^ n)) := by
  obtain ⟨f,hf⟩ := hd
  let s := (f - algebraMap ℝ R (eval 0 f))^2
  have es (x : Point) : eval x s = (eval x f - eval 0 f)^2 := by
    simp [s]
  refine ⟨s, by rw [es, sub_self, zero_pow (by decide)], ?_⟩
  intro n
  rw [response, map_mul, map_ofNat, map_add, eval_translate, eval_translate,
    zero_add, zero_add, map_pow (eval e) s n, map_pow (eval (-e)) s n, es e, es (-e)]
  exact mul_pos zero_lt_two (add_pos_of_pos_of_nonneg
    (pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hf.symm)) n) (pow_nonneg (sq_nonneg _) n))

theorem response_nonlocal (e : Point) (hd : Distinct 0 e) (T : Module.End ℝ (Fields J))
    (h : ∀ f, T (inc f) none = response e f) :
    ¬ ∀ s, Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s) T := by
  obtain ⟨s,hs,hpos⟩ := positive_probe e hd
  intro hl
  obtain ⟨n,hn⟩ := hl s
  have he := local_power s hs n T hn
  rw [h] at he
  exact (hpos n).ne' he

theorem probe_nonlocal {A : Type} (C : Calculus Q A (Fields J) (Fields J))
    (a : A) (e : Point) (z : Q)
    (hp : C.pair = pairing) (hv : C.vary = region.move)
    (he : ∀ y, C.value y a = probe e (g z).v y) (hd : Distinct 0 e) :
    ¬ ∀ s, Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s) (C.hessian z a) :=
  response_nonlocal e hd _ (probe_hessian C a e z hp hv he)

/-- At genuine nonzero separation the pair cannot be a single local
integral, regardless of the order of the spatial jets in the density. -/
theorem no_local_density (e : Point) (z : Q) (hd : Distinct 0 e) :
    ¬ ∃ a : L, ∀ y, region.calculus.value y a = probe e (g z).v y := by
  rintro ⟨a,ha⟩
  exact probe_nonlocal region.calculus a e z rfl rfl ha hd (region.hess_local z a)

/-- Coincidence is on the torus. Whole periods of the cover are allowed. -/
theorem local_density_iff (e : Point) (z : Q) :
    (∃ a : L, ∀ y, region.calculus.value y a = probe e (g z).v y) ↔ ¬ Distinct 0 e := by
  refine ⟨fun h hd => no_local_density e z hd h, fun hn => ?_⟩
  have same (f : R) : translate e f = f := by
    apply eval_ext
    intro x
    have eq : eval 0 (translate x f) = eval e (translate x f) := by
      by_contra he
      exact hn ⟨_,he⟩
    rw [eval_translate, eval_translate, zero_add, add_comm e] at eq
    exact eq.symm
  let k := kernel (g z).v
  refine ⟨(region.normal k 0).N square square, fun y => ?_⟩
  rw [((region.normal k 0).sym y).on_atom]
  change pairing (region.mom y square) (k.A y (region.mom y square)) =
    splitPair e (region.mom y square) (k.A y (region.mom y square))
  simp only [splitPair, same, pairing_def]

theorem no_local_density_near (z : Q) :
    ∀ᶠ e : Point in 𝓝[≠] 0, ¬ ∃ a : L, ∀ y, region.calculus.value y a = probe e (g z).v y :=
  distinct_near.mono fun e h => no_local_density e z (by simpa only [zero_add] using h 0)

#print axioms positive_probe
#print axioms response_nonlocal
#print axioms probe_nonlocal
#print axioms no_local_density
#print axioms local_density_iff
#print axioms no_local_density_near
end ADM.Quantum.Resonance
