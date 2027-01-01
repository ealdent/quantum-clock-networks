import FluxPairing

/-! A geometric reading for the Abelian Euclidean model.

Part of the inverse-curl pairing is a known family of Dirac observables
(Thiemann, arXiv:2207.08302, §7). Keep the trace too. Each normalized
diagonal entry advances by the same integral of the lapse times det E.
Here the topology is explicit: all three fluxes must be exact. -/
noncomputable section
open FieldTest
namespace Electric.Chart
variable {R : Type} [CommRing R] [Algebra ℝ R] (C : Chart (Fin 3) R)

/-- Linear combination in the three internal directions. -/
def mix (u : Vec ℝ) : C.Triad →ₗ[ℝ] C.Flux :=
  u 0 • LinearMap.fst ℝ _ _ +
  u 1 • ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)) +
  u 2 • ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))

theorem mix_eq (u : Vec ℝ) (e : C.Triad) :
    C.mix u e = u 0 • e.1 + u 1 • e.2.1 + u 2 • e.2.2 := rfl

def det (e : C.Triad) := triple e.1.val e.2.1.val e.2.2.val

variable {C}

theorem ExactFrame.mix {e : C.Triad} (h : C.ExactFrame e) (u : Vec ℝ) :
    C.Exact (C.mix u e) := by
  let s := LinearMap.range C.rot
  exact s.add_mem (s.add_mem (s.smul_mem _ h.1) (s.smul_mem _ h.2.1)) (s.smul_mem _ h.2.2)

theorem ExactFrame.add {e e' : C.Triad} (h : C.ExactFrame e) (k : C.ExactFrame e') :
    C.ExactFrame (e + e') :=
  ⟨(LinearMap.range C.rot).add_mem h.1 k.1, (LinearMap.range C.rot).add_mem h.2.1 k.2.1, (LinearMap.range C.rot).add_mem h.2.2 k.2.2⟩

theorem ExactFrame.smul {e : C.Triad} (h : C.ExactFrame e) (t : ℝ) :
    C.ExactFrame (t • e) :=
  ⟨(LinearMap.range C.rot).smul_mem t h.1, (LinearMap.range C.rot).smul_mem t h.2.1, (LinearMap.range C.rot).smul_mem t h.2.2⟩

theorem exact_spatial (X : Vec R) (e : C.Triad) : C.ExactFrame ((C.spatial X).ev e) := by
  rw [C.spatial_ev]
  exact ⟨C.moved_exact _ _, C.moved_exact _ _, C.moved_exact _ _⟩

theorem exact_normal (f : R) (e : C.Triad) : C.ExactFrame ((C.normal f).ev e) := by
  rw [C.normal_ev]
  exact ⟨C.twisted_exact _ _ _, C.twisted_exact _ _ _, C.twisted_exact _ _ _⟩

namespace Integral
variable (L : C.Integral) (u v : Vec ℝ) (X : Vec R) (f : R) {e : C.Triad}

/-- This signed integral is a rate of four-volume for densitized lapse f.
It can vanish, for instance for some sign-changing f. -/
def rate (f : R) (e : C.Triad) : ℝ := L.avg (f * C.det e)

theorem spatial_mix (e : C.Triad) :
    C.mix u ((C.spatial X).ev e) = C.move X (C.mix u e) := by
  simp only [C.spatial_ev, mix_eq, map_add, map_smul]

/-- Real polynomial whose value is one half of a mutual helicity. -/
def entry : Expr C.Triad ℝ :=
  .lin ((2 : ℝ)⁻¹ • LinearMap.id) (.bil L.link (.lin (C.mix u) .var) (.lin (C.mix v) .var))

theorem entry_ev (e : C.Triad) :
    (L.entry u v).ev e = (2 : ℝ)⁻¹ * L.link (C.mix u e) (C.mix v e) := rfl

theorem entry_d (P : C.Gen) (e : C.Triad) :
    (P.along (L.entry u v)).ev e =
      (2 : ℝ)⁻¹ * (L.link (C.mix u (P.ev e)) (C.mix v e) +
        L.link (C.mix u e) (C.mix v (P.ev e))) := rfl

/-! ## Nonzero background flux

An individual matrix entry needs only the two indicated combinations
to be exact. This permits a clock even when the other directions carry
nonzero topological flux. -/

theorem triple_mix (A B : Vec R) (e : C.Triad) :
    triple A B (C.mix v e).val =
    v 0 • triple A B e.1.val + v 1 • triple A B e.2.1.val + v 2 • triple A B e.2.2.val := by
  simp only [mix_eq, triple, dot, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, smul_add]
  abel

theorem advance_pair (hv : C.Exact (C.mix v e)) :
    L.link (C.mix u ((C.normal f).ev e)) (C.mix v e) = dot u v * L.rate f e := by
  rw [C.normal_ev, C.mix_eq]
  have h (A B : Vec R) : triple A B A = 0 := by rw [triple_rotate, triple_repeat]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    L.link_twist _ _ _ hv, triple_mix, h, triple_repeat, smul_zero, zero_add, add_zero, rate,
    det, dot, mul_smul_comm]
  rw [triple_rotate e.2.1.val e.2.2.val e.1.val, triple_rotate e.2.2.val e.1.val e.2.1.val]
  ring

theorem normal_pair (hu : C.Exact (C.mix u e)) (hv : C.Exact (C.mix v e)) :
    ((C.normal f).along (L.entry u v)).ev e = dot u v * L.rate f e := by
  rw [entry_d, L.link_comm hu ((exact_normal f e).mix v), L.advance_pair u v f hv,
    L.advance_pair v u f hu]
  unfold dot
  ring

theorem spatial_pair (hu : C.Exact (C.mix u e)) (hv : C.Exact (C.mix v e)) :
    ((C.spatial X).along (L.entry u v)).ev e = 0 := by
  rw [entry_d, L.link_comm hu ((exact_spatial X e).mix v),
    spatial_mix, spatial_mix, L.link_move X _ hv, L.link_move X _ hu,
    triple_skew X (C.mix u e).val, map_neg]
  ring

/-- The matrix changes in one direction only. -/
theorem normal_entry (he : C.ExactFrame e) :
    ((C.normal f).along (L.entry u v)).ev e = dot u v * L.rate f e :=
  L.normal_pair u v f (he.mix u) (he.mix v)

theorem spatial_entry (he : C.ExactFrame e) :
    ((C.spatial X).along (L.entry u v)).ev e = 0 :=
  L.spatial_pair u v X (he.mix u) (he.mix v)

/-- A coefficient vanishes for all lapses if and only if the chosen
directions are orthogonal, provided there is one nonzero rate. -/
theorem stationary_iff (he : C.ExactFrame e) (live : ∃ n, L.rate n e ≠ 0) :
    (∀ n, ((C.normal n).along (L.entry u v)).ev e = 0) ↔ dot u v = 0 := by
  simp only [L.normal_entry u v _ he]
  obtain ⟨n, hn⟩ := live
  exact ⟨fun h => (mul_eq_zero.mp (h n)).resolve_right hn, fun h _ => by rw [h, zero_mul]⟩

/-- A reading from the field alone, without adjoining a material clock. -/
def clock : Expr C.Triad ℝ := L.entry u u

theorem clock_rate (he : C.Exact (C.mix u e)) (hu : dot u u = 1) :
    ((C.normal f).along (L.clock u)).ev e = L.rate f e := by
  rw [clock, normal_pair _ _ _ _ he he, hu, one_mul]

theorem clock_shift (he : C.Exact (C.mix u e)) :
    ((C.spatial X).along (L.clock u)).ev e = 0 := L.spatial_pair u u X he he

/-- Comparing two unit directions is a Dirac observable. -/
def offset : Expr C.Triad ℝ :=
  .add (L.clock v) (.lin (-LinearMap.id) (L.clock u))

theorem offset_ev (e : C.Triad) :
    (L.offset u v).ev e = (L.clock v).ev e - (L.clock u).ev e := by
  simp [offset, sub_eq_add_neg]

theorem offset_d (P : C.Gen) (e : C.Triad) :
    (P.along (L.offset u v)).ev e =
      (P.along (L.clock v)).ev e - (P.along (L.clock u)).ev e := by
  simp [offset, sub_eq_add_neg]

theorem offset_fixed (he : C.Exact (C.mix u e)) (he' : C.Exact (C.mix v e)) (hu : dot u u = 1) (hv : dot v v = 1) :
    ((C.normal f).along (L.offset u v)).ev e = 0 ∧
    ((C.spatial X).along (L.offset u v)).ev e = 0 := by
  rw [offset_d, offset_d, L.clock_rate u f he hu, L.clock_rate v f he' hv,
    L.clock_shift u X he, L.clock_shift v X he', sub_self, sub_self]
  exact ⟨rfl, rfl⟩


/-- Operational meaning of the chosen calibration. The response to
each lapse is the four-volume rate, the response to every shift is zero.
This tests arbitrary functions, including functions outside our
polynomial domain. -/
def VolumeClock (s : Set C.Triad) (T : C.Triad → ℝ) : Prop :=
  ∀ e ∈ s, (∀ f, HasDerivAt (fun t : ℝ => T (e + t • (C.normal f).ev e)) (L.rate f e) 0) ∧
    ∀ X, HasDerivAt (fun t : ℝ => T (e + t • (C.spatial X).ev e)) 0 0

theorem real_line (P : C.Gen) (a : Expr C.Triad ℝ) (e : C.Triad) :
    HasDerivAt (fun t : ℝ => a.ev (e + t • P.ev e)) ((P.along a).ev e) 0 := by
  have real_plot {f : ℝ → ℝ} {v : ℝ} (h : Plot ℝ f v) : HasDerivAt f v 0 := by
    induction h with
    | simple q x => exact q.smul_const x
    | add _ _ ih ik => exact ih.add ik
  exact real_plot (Expr.line P a e)

theorem volume_clock {s : Set C.Triad} (hu : dot u u = 1)
    (hs : ∀ e ∈ s, C.Exact (C.mix u e)) : L.VolumeClock s (L.clock u).ev := by
  intro a ha
  constructor
  · intro n
    rw [← L.clock_rate u n (hs a ha) hu]
    exact real_line _ _ _
  · intro Y
    simpa only [L.clock_shift u Y (hs a ha)] using real_line (C.spatial Y) (L.clock u) a

/-- Offsets give actual complex solutions on the stated sector. -/
def state : Wave C.Triad :=
  test (.lin Complex.ofRealCLM.toLinearMap (L.offset u v))

theorem state_eq (e : C.Triad) : (L.state u v).val e = ((L.offset u v).ev e : ℂ) := rfl

theorem solution (he : C.Exact (C.mix u e)) (he' : C.Exact (C.mix v e))
    (hu : dot u u = 1) (hv : dot v v = 1) :
    (momentum (C.normal f) (L.state u v)).val e = 0 ∧
      (momentum (C.spatial X) (L.state u v)).val e = 0 := by
  obtain ⟨a, b⟩ := L.offset_fixed u v X f he he' hu hv
  simp only [momentum, state, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, act_test, Expr.along_lin, Expr.ev_lin, a, b, map_zero, smul_zero, and_self]

#print axioms exact_normal
#print axioms normal_pair
#print axioms spatial_pair
#print axioms stationary_iff
#print axioms offset_fixed
#print axioms volume_clock
#print axioms solution

end Integral
end Electric.Chart
