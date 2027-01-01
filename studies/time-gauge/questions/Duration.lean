import HowLong
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/- How long is there time in a quantum universe? Nothing is assumed about its energies here. The answer is one number: the first time after which the whole universe is again what it was. -/
namespace Duration
open Typical Untold Bare Beats Filter Boundless Chance Returns Solved Generate Stretched HowLong
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The motion on a part of the states that it does not leave. -/
def part (V : ℝ → J →ₗᵢ[ℂ] J) (S : Submodule ℂ J) (h : ∀ t, ∀ x ∈ S, V t x ∈ S) (t : ℝ) : S →ₗᵢ[ℂ] S where
  toFun x := ⟨V t x, h t x x.2⟩
  map_add' x y := Subtype.ext (map_add (V t) (x : J) y)
  map_smul' z x := Subtype.ext (map_smul (V t) z (x : J))
  norm_map' x := (V t).norm_map x

theorem part_motion (m : Motion V) {S : Submodule ℂ J} (h : ∀ t, ∀ x ∈ S, V t x ∈ S) : Motion (part V S h) where
  none x := Subtype.ext (m.none x)
  add s t x := Subtype.ext (m.add s t x)
  cont x := (m.cont x).subtype_mk _

/-- A state that the energy operator only multiplies by a number has a sharp energy. -/
theorem level_of (m : Motion V) {z : Dom V} {l : ℂ} (h : gen V z = l • (z : J)) (z0 : z ≠ 0) : l = (l.re : ℂ) ∧ Level V l.re z := by
  have d : ∀ t, HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * l * t) • V t z) 0 t := fun t => by
    have a := deriv_at m.add (hasDerivAt_gen z) t
    have e : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * l * t)) (Complex.exp (Complex.I * l * t) * (Complex.I * l)) t := by
      have := (((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * l)).cexp
      simpa using this
    refine (e.smul a).congr_deriv ?_
    rw [h, map_smul, map_smul]; module
  have c : ∀ t : ℝ, V t z = Complex.exp (-(Complex.I * l * t)) • (z : J) := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, m.none] at this
    have q := congrArg (Complex.exp (-(Complex.I * l * t)) • ·) this
    beta_reduce at q
    rwa [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at q
  have zn : ‖(z : J)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => z0 (Subtype.ext h)
  have r : l = (l.re : ℂ) := by
    have n := (V 1).norm_map z
    rw [c, norm_smul] at n
    have n1 : ‖Complex.exp (-(Complex.I * l * (1 : ℝ)))‖ = 1 := mul_right_cancel₀ zn (n.trans (one_mul _).symm)
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at n1
    simp at n1
    exact Complex.ext rfl (by simp [n1])
  refine ⟨r, fun t => ?_⟩
  rw [c t]
  nth_rw 1 [r]
  congr 1
  unfold Kasner.phase
  congr 1; push_cast; ring

variable [CompleteSpace J]

/-- A state that is only multiplied by a number after some time is not at right angles to all states with sharp energies. -/
theorem kept (m : Motion V) {x : ℝ} (x0 : 0 < x) {μ : ℂ} {u : J} (u0 : u ≠ 0) (h : V x u = μ • u) : ∃ s, Sharp V s ∧ ⟪s, u⟫_ℂ ≠ 0 := by
  let N : Submodule ℂ J := LinearMap.ker ((V x).toLinearMap - μ • LinearMap.id)
  have mem : ∀ y, y ∈ N ↔ V x y = μ • y := fun y => sub_eq_zero
  have cl : IsClosed (N : Set J) := isClosed_singleton.preimage ((V x).continuous.sub (continuous_const_smul μ))
  haveI : CompleteSpace N := cl.completeSpace_coe
  have stays : ∀ t, ∀ y ∈ N, V t y ∈ N := fun t y hy => by
    rw [mem] at hy ⊢
    rw [← m.add, add_comm, m.add, hy, map_smul]
  have full := rounds (part_motion m stays) x0 ⟨μ, fun y => Subtype.ext ((mem y).mp y.2)⟩
  by_contra none
  push_neg at none
  let u' : N := ⟨u, (mem u).mpr h⟩
  have z : ∀ y : N, ⟪y, u'⟫_ℂ = 0 := fun y => closure_minimal (s := (Submodule.span ℂ {x | Sharp (part V N stays) x} : Set N)) (t := {y | ⟪y, u'⟫_ℂ = 0}) (fun y hy => by
    show ⟪y, u'⟫_ℂ = 0
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl⟩ := hy
      exact none y ⟨l, fun t => congrArg Subtype.val (hl t)⟩
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]) (isClosed_eq (by fun_prop) continuous_const) (full y)
  exact u0 (congrArg Subtype.val (inner_self_eq_zero.mp (z u')))

/-- The part of the universe that is made of states with sharp energies. -/
def tones (V : ℝ → J →ₗᵢ[ℂ] J) : Submodule ℂ J := (Submodule.span ℂ {x | Sharp V x}).topologicalClosure

omit [CompleteSpace J] in
theorem tones_stay (m : Motion V) (t : ℝ) : ∀ x ∈ tones V, V t x ∈ tones V := fun x hx => by
  refine map_mem_closure (V t).continuous hx fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl⟩ := hy
    exact Submodule.subset_span ⟨l, fun s => by rw [← m.add, add_comm, m.add, hl, map_smul]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

omit [CompleteSpace J] in
theorem rest_stays (m : Motion V) (t : ℝ) : ∀ x ∈ (tones V)ᗮ, V t x ∈ (tones V)ᗮ := fun x hx => by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have := hx _ (tones_stay m (-t) y hy)
  rwa [m.turn (-t), neg_neg] at this

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k n : ℕ}

/-- **A question with a "yes" state that is not made of sharp energies never comes back.** -/
theorem gone (m : Motion V) (w : World V ι U H ψ) {c : Fin (n + 1) → D} (out : ι (c 0) ∉ tones V) {x : ℝ} (x0 : 0 < x) : asked V ι c x ≠ asked V ι c 0 := fun back => by
  obtain ⟨B, hB⟩ := mixes w back
  haveI : CompleteSpace (tones V) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Q : J →ₗ[ℂ] J := (tones V)ᗮ.starProjection.toLinearMap
  have QV : ∀ y, Q (V x y) = V x (Q y) := fun y => by
    have a : V x y = V x ((tones V).starProjection y) + V x (Q y) := by
      rw [← map_add]; congr 1; exact ((tones V).starProjection_add_starProjection_orthogonal y).symm
    show (tones V)ᗮ.starProjection (V x y) = _
    rw [a, map_add, show (tones V)ᗮ.starProjection (V x (Q y)) = V x (Q y) from Submodule.starProjection_eq_self_iff.mpr (rest_stays m x _ (Submodule.starProjection_apply_mem _ y)),
      (Submodule.starProjection_apply_eq_zero_iff _).mpr (Submodule.le_orthogonal_orthogonal _ (tones_stay m x _ (Submodule.starProjection_apply_mem _ y))), zero_add]
  let W : Submodule ℂ J := Submodule.span ℂ (Set.range fun i => Q (ι (c i)))
  have WV : ∀ y ∈ W, V x y ∈ W := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      beta_reduce
      rw [← QV, hB, map_sum]
      exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have WQ : W ≤ (tones V)ᗮ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.starProjection_apply_mem _ _)
  let f : Module.End ℂ W := (V x).toLinearMap.restrict WV
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have q0 : Q (ι (c 0)) ≠ 0 := fun h => out (by
    have := (Submodule.starProjection_apply_eq_zero_iff _).mp h
    rwa [Submodule.orthogonal_orthogonal] at this)
  haveI : Nontrivial W := ⟨⟨⟨_, Submodule.subset_span ⟨0, rfl⟩⟩, 0, fun h => q0 (congrArg Subtype.val h)⟩⟩
  haveI : Module.Finite ℂ (Module.End ℂ W) := Module.Finite.linearMap ℂ ℂ W W
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ f
  obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
  obtain ⟨s, hs, ne⟩ := kept m x0 (u := (u : J)) (μ := μ) (fun h => hu.2 (Subtype.ext h)) (congrArg Subtype.val hu.apply_eq_smul)
  exact ne ((Submodule.mem_orthogonal _ _).mp (WQ u.2) s (Submodule.le_topologicalClosure _ (Submodule.subset_span hs)))

/-- **Almost no question comes back before the universe does**, whatever its energies are. -/
theorem lasts (m : Motion V) (w : World V ι U H ψ) (dense : DenseRange ι) (room : ∃ v : Fin (n + 2) → J, LinearIndependent ℂ v) {T : ℝ} (T0 : 0 < T) (no : ∀ x, 0 < x → x < T → ¬Whole V x) :
    ∃ P : (Fin (n + 1) → D) → Prop, Firm P ∧ ∀ c, P c → ∀ x, |x| < T → asked V ι c x = asked V ι c 0 → x = 0 := by
  by_cases full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)
  · exact HowLong.lasts w dense full room T0 no
  have far : ∃ d : D, ι d ∉ tones V := by
    by_contra h
    push_neg at h
    refine full fun y => ?_
    have : y ∈ closure (tones V : Set J) := closure_mono (by rintro _ ⟨d, rfl⟩; exact h d) (dense y)
    rwa [(show IsClosed (tones V : Set J) from Submodule.isClosed_topologicalClosure _).closure_eq] at this
  refine ⟨fun c => ι (c 0) ∉ tones V, ⟨?_, fun d hd c => ?_⟩, fun c hc x _ back => ?_⟩
  · obtain ⟨d, hd⟩ := far
    exact ⟨fun _ => d, hd⟩
  · refine Set.Subsingleton.countable fun a ha b hb => ?_
    simp only [Set.mem_setOf_eq, not_not] at ha hb
    by_contra ne
    -- Two points of the line in the part would take the whole line into it.
    refine hd ?_
    have ab : ((a : ℂ) - b) ≠ 0 := sub_ne_zero.mpr fun h => ne (Complex.ofReal_injective h)
    have e : ι (d 0) = ((a : ℂ) - b)⁻¹ • ((a : ℂ) • ι ((d + (b : ℂ) • c) 0) - (b : ℂ) • ι ((d + (a : ℂ) • c) 0)) := by
      rw [eq_inv_smul_iff₀ ab]
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]; module
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha))
  · rcases lt_trichotomy x 0 with h | h | h
    · exact absurd (negate w back) (gone m w hc (by linarith))
    · exact h
    · exact absurd back (gone m w hc h)

/-- **How long is there time?** Take any quantum universe, that is any motion of its states, with more states than the question has "yes" states. Almost all questions tell the time from their bare readings in every interval shorter than `T`, if and only if the whole universe is not again what it was after any time shorter than `T`. -/
theorem exactly (m : Motion V) (room : ∃ v : Fin (n + 2) → J, LinearIndependent ℂ v) {T : ℝ} (T0 : 0 < T) :
    Sure {c : Fin (n + 1) → Dom V | Reads V (ins V) c T} ↔ ∀ x, 0 < x → x < T → ¬Whole V x := by
  have w := world m.none m.add m.cont (ψ := 0) fun _ _ => rfl
  refine ⟨fun h x x0 xT whole => empty_sure (h.mono fun c hc => ?_), fun no => ?_⟩
  · obtain ⟨⟨κ, p⟩, -⟩ := hc (Set.Icc (0 : ℝ) x) Subtype.val 0 x Subtype.val_injective x0.le (by linarith) Subtype.range_coe
    exact stops w x0 whole c (a := 0) (fun y y0 yx => ⟨⟨y, y0, by linarith⟩, rfl⟩) κ _ p
  · obtain ⟨P, hP, h⟩ := lasts m w m.all room T0 no
    refine (hP.sure (Q := fun c => ∀ x, |x| < T → asked V (ins V) c x = asked V (ins V) c 0 → x = 0) h fun c z z0 q x hx back => ?_).mono fun c hc => reads_of w T0 hc
    rw [asked_scale c z0] at back
    exact q x hx back

omit [CompleteSpace J] in
/-- If the energy operator multiplies every state of a part by some number, it is the same number for all of them. -/
theorem one_number (m : Motion V) {S : Submodule ℂ (Dom V)} (some : ∀ z ∈ S, ∃ l : ℂ, gen V z = l • (z : J)) : ∃ l : ℝ, ∀ z ∈ S, Level V l z := by
  by_cases h : ∃ z ∈ S, z ≠ 0
  · obtain ⟨a, ha, a0⟩ := h
    obtain ⟨l, hl⟩ := some a ha
    refine ⟨l.re, fun z hz => ?_⟩
    obtain ⟨r, -⟩ := level_of m hl a0
    rcases eq_or_ne z 0 with rfl | z0
    · intro t; show V t 0 = _ • (0 : J); rw [map_zero, smul_zero]
    obtain ⟨l', hl'⟩ := some z hz
    obtain ⟨l'', hs⟩ := some (a + z) (S.add_mem ha hz)
    have a0' : (a : J) ≠ 0 := fun h => a0 (Subtype.ext h)
    have e : l' = l := by
      have q : (l - l'') • (a : J) + (l' - l'') • (z : J) = 0 := by
        have : l • (a : J) + l' • (z : J) = l'' • ((a : J) + z) := by rw [← hl, ← hl', ← map_add]; exact hs
        rw [sub_smul, sub_smul, sub_add_sub_comm, this, smul_add, sub_self]
      by_cases ne : l' = l''
      · rw [← ne, sub_self, zero_smul, add_zero] at q
        exact (sub_eq_zero.mp ((smul_eq_zero.mp q).resolve_right a0')).symm
      · -- Then the two states are the same up to a number.
        have zs : (z : J) = (-(l' - l'')⁻¹ * (l - l'')) • (a : J) := by
          have := congrArg ((l' - l'')⁻¹ • ·) q
          beta_reduce at this
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ne), one_smul, smul_zero] at this
          rw [neg_mul, neg_smul]; exact eq_neg_of_add_eq_zero_right this
        have zs' : z = (-(l' - l'')⁻¹ * (l - l'')) • a := Subtype.ext zs
        have : l' • (z : J) = l • (z : J) := by rw [← hl', zs', map_smul, hl]; show _ = l • (_ • (a : J)); rw [smul_comm]
        exact smul_left_injective ℂ (fun h => z0 (Subtype.ext h)) this
    rw [e] at hl'
    exact (level_of m hl' z0).2
  · push_neg at h
    exact ⟨0, fun z hz t => by rw [h z hz]; show V t 0 = _ • (0 : J); rw [map_zero, smul_zero]⟩

/-- **In a universe that is never again what it was, every unchanging state is seen to change** by some question. -/
theorem sees (m : Motion V) (big : ¬FiniteDimensional ℂ J) (never : ∀ x, 0 < x → ¬Whole V x) (ψ : Dom V →ₗ[ℂ] ℂ) (ψ0 : ψ ≠ 0) (still : ∀ t x, ψ (move V m.add t x) = ψ x) (k : ℕ) : ∃ c : Fin (k + 2) → Dom V, Sees (ins V) (gen V) ψ c := by
  have w := world m.none m.add m.cont still
  have dense : DenseRange (ins V) := m.all
  have period : ∀ l : ℝ, ∃ x, 0 < x ∧ Kasner.phase (x * l) = 1 := fun l => by
    rcases eq_or_ne l 0 with rfl | l0
    · exact ⟨1, one_pos, by rw [mul_zero, Kasner.phase_zero]⟩
    · refine ⟨2 * Real.pi / |l|, by have := Real.pi_pos; have := abs_pos.mpr l0; positivity, ?_⟩
      have two : ∀ a : ℝ, Kasner.phase (2 * Real.pi * a) = 1 ↔ Kasner.phase (-(2 * Real.pi * a)) = 1 := fun a => by
        have q := Kasner.phase_add (2 * Real.pi * a) (-(2 * Real.pi * a))
        rw [add_neg_cancel, Kasner.phase_zero] at q
        exact ⟨fun h => by rw [h, one_mul] at q; exact q.symm, fun h => by rw [h, mul_one] at q; exact q.symm⟩
      have base : Kasner.phase (-(2 * Real.pi * 1)) = 1 := by
        unfold Kasner.phase
        rw [show -Complex.I * ((-(2 * Real.pi * 1) : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
      rcases abs_cases l with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, div_mul_cancel₀ _ l0, ← mul_one (2 * Real.pi)]; exact (two 1).mpr base
      · rw [h, div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ l0, ← mul_one (2 * Real.pi)]; exact base
  -- All states of the domain are again what they were when they have the energies `l` and zero only.
  have back : ∀ x, (∀ z : Dom V, V x z = z) → Whole V x := fun x h => ⟨1, fun y => by
    rw [one_smul]
    exact dense.induction_on (p := fun y => V x y = y) y (isClosed_eq (V x).continuous continuous_id) h⟩
  rcases fine m.none m.add dense ψ0 still with long | ⟨Ψ, P, e⟩
  · refine (endless dense long (fun μ => ?_) k).1.nonempty
    by_contra h
    push_neg at h
    obtain ⟨l, hl⟩ := one_number m (S := ⊤) fun z _ => ⟨μ, h z⟩
    obtain ⟨x, x0, hx⟩ := period l
    exact never x x0 (back x fun z => by rw [hl z trivial, hx, one_smul])
  · have h0 := Decided.zero w e dense
    have bigD : ¬FiniteDimensional ℂ (Dom V) := fun fd => big (by
      have : LinearMap.range (ins V).toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
        have c : IsClosed (LinearMap.range (ins V).toLinearMap : Set J) := Submodule.closed_of_finiteDimensional _
        have : x ∈ closure (LinearMap.range (ins V).toLinearMap : Set J) := dense x
        rwa [c.closure_eq] at this
      exact Module.Finite.of_surjective (ins V).toLinearMap (LinearMap.range_eq_top.mp this))
    obtain ⟨z, oz, two⟩ : ∃ z : Dom V, ⟪Ψ, z⟫_ℂ = 0 ∧ ∀ l : ℂ, gen V z ≠ l • ins V z := by
      by_contra h
      push_neg at h
      obtain ⟨l, hl⟩ := one_number m (S := LinearMap.ker (innerₛₗ ℂ Ψ)) fun z hz => h z hz
      obtain ⟨x, x0, hx⟩ := period l
      have fix : V x Ψ = Ψ := by
        have := (level_of m (z := Ψ) (l := 0) (by rw [h0, zero_smul]) P).2 x
        rwa [Complex.zero_re, mul_zero, Kasner.phase_zero, one_smul] at this
      refine never x x0 (back x fun z => ?_)
      let a := ⟪Ψ, z⟫_ℂ / ⟪Ψ, Ψ⟫_ℂ
      have o : z - a • Ψ ∈ LinearMap.ker (innerₛₗ ℂ Ψ) := by
        show ⟪Ψ, z - a • Ψ⟫_ℂ = 0
        rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr P), sub_self]
      have q := hl _ o x
      rw [hx, one_smul] at q
      have s : (z : J) = ((z - a • Ψ : Dom V) : J) + a • (Ψ : J) := by show (z : J) = (z : J) - a • (Ψ : J) + _; rw [sub_add_cancel]
      rw [s, map_add, map_smul, fix, q]
    rw [e]
    exact Measured.found dense (Suffices.sym w) h0 P bigD oz two k

/-- **Time for as long as one likes.** Let a universe with infinitely many states never be again what it was. Take any state `ψ` of it that never changes, and any length `T`. Almost every question with two or more "yes" states sees time, and its bare readings tell the time in every interval shorter than `T`. -/
theorem emerges (m : Motion V) (big : ¬FiniteDimensional ℂ J) (never : ∀ x, 0 < x → ¬Whole V x) (ψ : Dom V →ₗ[ℂ] ℂ) (ψ0 : ψ ≠ 0) (still : ∀ t x, ψ (move V m.add t x) = ψ x) (k : ℕ) {T : ℝ} (T0 : 0 < T) :
    Sure {c : Fin (k + 2) → Dom V | Time V (ins V) ψ c ∧ Reads V (ins V) c T} := by
  have w := world m.none m.add m.cont still
  have room : ∃ v : Fin (k + 1 + 2) → J, LinearIndependent ℂ v := exists_linearIndependent_of_le_rank (by
    by_contra few
    push_neg at few
    exact big (Module.rank_lt_aleph0_iff.mp (few.trans (Cardinal.nat_lt_aleph0 _))))
  obtain ⟨P, hP, h⟩ := lasts m w m.all room T0 fun x x0 _ => never x x0
  have fs : Firm fun c : Fin (k + 2) → Dom V => Sees (ins V) (gen V) ψ c := ⟨sees m big never ψ ψ0 still k, fun d hd c => (Decided.sees hd c).countable⟩
  refine ((fs.and hP).sure (Q := fun c => Sees (ins V) (gen V) ψ c ∧ ∀ x, |x| < T → asked V (ins V) c x = asked V (ins V) c 0 → x = 0) (fun c hc => ⟨hc.1, h c hc.2⟩) fun c z z0 q => ⟨sees_scale q.1 z0, fun x hx back => ?_⟩).mono fun c hc => ⟨time w hc.1, reads_of w T0 hc.2⟩
  rw [asked_scale c z0] at back
  exact q.2 x hx back

#print axioms gone
#print axioms lasts
#print axioms exactly
#print axioms sees
#print axioms emerges
end Duration
