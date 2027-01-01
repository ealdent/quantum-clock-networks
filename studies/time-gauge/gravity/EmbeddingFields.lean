import EmbeddingAlgebra
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Operators on functionals of the two radial functions

Pull the jet construction back to actual fields near a finite set of spheres.
The argument allows repeated labels. A smearing profile is a smooth function
of the radial variable. The displacement and its radial derivatives are taken
along actual fields. The admissible set is local so any such displacement
gives an allowed line for sufficiently small parameter.
-/

noncomputable section
open Filter JetTest
open scoped Topology ContDiff

namespace JetTest

theorem Test.smooth_curve {A : Type} {K : Patch A} {a : Space A → ℝ} (ha : Test K a)
    {g : ℝ → Space A} {t : ℝ} (hg : ∀ᶠ s in 𝓝 t, g s ∈ K.good)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun s => g s i) t) :
    ContDiffAt ℝ ∞ (fun s => a (g s)) t := by
  induction ha with
  | coord i => exact hv i
  | const c => exact contDiffAt_const
  | add _ _ da db => exact da.add db
  | mul _ _ da db => exact da.mul db
  | apply _ f h da => exact (h _ hg.self_of_nhds).comp t da
  | congr _ e da => exact da.congr_of_eventuallyEq (hg.mono fun _ hs => (e _ hs).symm)

end JetTest

namespace Schwarzschild.EmbeddingAlgebra.Fields

abbrev Pair := Bool → ℝ → ℝ
abbrev Deformation := Pair → Pair

variable {I : Type} [Finite I] {r : I → ℝ} {f g : Pair} {P : Head I} {V : Deformation}

/-- Smooth around each sampled radius. No condition at unsampled ends. -/
def Nearby (r : I → ℝ) (f : Pair) :=
  ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i b, ContDiffAt ℝ ∞ (f b) (r i + s)

def Allowed (r : I → ℝ) (f : Pair) := Nearby r f ∧ sample r f 0 ∈ (patch I).good

theorem derivatives {a : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ ∞ a t) (n : ℕ) :
    ContDiffAt ℝ ∞ (deriv^[n] a) t := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact smooth_deriv ih

omit [Finite I] in
theorem sample_smooth {t : ℝ} (hf : ∀ i b, ContDiffAt ℝ ∞ (f b) (r i + t))
    (j : Index I) : ContDiffAt ℝ ∞ (fun s => sample r f s j) t := by
  rcases j with ⟨i, _ | ⟨b, n⟩⟩
  · exact contDiffAt_const.add contDiffAt_id
  · exact (derivatives (hf i b) n).comp t (contDiffAt_const.add contDiffAt_id)

omit [Finite I] in
theorem sample_velocity {t : ℝ} (hf : ∀ i b, ContDiffAt ℝ ∞ (f b) (r i + t))
    (j : Index I) : HasDerivAt (fun s => sample r f s j) (radial (sample r f t) j) t := by
  rcases j with ⟨i, _ | ⟨b, n⟩⟩
  · exact (hasDerivAt_id' t).const_add (r i)
  · change HasDerivAt (fun s => deriv^[n] (f b) (r i + s)) (deriv^[n+1] (f b) (r i + t)) t
    rw [Function.iterate_succ_apply']
    have h := ((derivatives (hf i b) n).differentiableAt (by simp)).hasDerivAt
    simpa only [mul_one, Function.comp_def] using h.comp t ((hasDerivAt_id' t).const_add (r i))

theorem Allowed.near (h : Allowed r f) : ∀ᶠ s in 𝓝 (0 : ℝ), sample r f s ∈ (patch I).good := by
  have smooth := sample_smooth h.1.self_of_nhds
  apply eventually_all.mpr
  intro i
  obtain ⟨h, u, v⟩ := h.2 i
  have c := (smooth (atJet i false 0)).continuousAt.mul (smooth (atJet i true 0)).continuousAt
  exact (c.eventually (gt_mem_nhds h)).and
    (((smooth (atJet i false 1)).continuousAt.eventually (gt_mem_nhds u)).and
      ((smooth (atJet i true 1)).continuousAt.eventually (lt_mem_nhds v)))

theorem sampled {a : Jets I → ℝ} (ha : Test (patch I) a) (h : Allowed r f) (n : ℕ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), total n a (sample r f s) =
      deriv^[n] (fun t => a (sample r f t)) s := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [h.1, h.near.eventually_nhds, ih.eventually_nhds] with s hs hg he
    rw [total_next, Function.iterate_succ_apply']
    have eq := ((ha.total n).curve (P := radial) hg.self_of_nhds hg (sample_velocity hs)).deriv
    exact eq.symm.trans (Filter.EventuallyEq.deriv_eq he)

theorem translate (a : ℝ → ℝ) (r : ℝ) (n : ℕ) :
    deriv^[n] (fun t => a (r + t)) = fun t => deriv^[n] a (r + t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext (deriv_comp_const_add _ _)

/-- The head agrees with an actual deformation of the two functions. -/
def Realizes (r : I → ℝ) (P : Head I) (V : Deformation) :=
  ∀ f i b s, P i b (sample r f s) = V f b (r i + s)

theorem Realizes.smooth (v : Realizes r P V) (hp : Regular (patch I) P)
    (h : Allowed r f) : Nearby r (V f) := by
  filter_upwards [h.1, h.near.eventually_nhds] with s hs hg
  intro i b
  have e := (hp i b).smooth_curve hg (sample_smooth hs)
  simp only [v f] at e
  have d : ContDiffAt ℝ ∞ (fun t => t - r i) (r i + s) := contDiffAt_id.sub contDiffAt_const
  have hs' : ContDiffAt ℝ ∞ (fun t => V f b (r i + t)) (r i + s - r i) := by
    rwa [add_sub_cancel_left]
  simpa only [Function.comp_def, add_sub_cancel] using hs'.comp (r i + s) (f := fun t => t - r i) d

theorem Realizes.jets (v : Realizes r P V) (hp : Regular (patch I) P)
    (h : Allowed r f) (i : I) (b : Bool) (n : ℕ) :
    prolong P (sample r f 0) (atJet i b n) = deriv^[n] (V f b) (r i + 0) := by
  have e := (sampled (hp i b) h n).self_of_nhds
  rw [show (fun s => P i b (sample r f s)) = fun s => V f b (r i + s) from funext (v f i b),
    translate] at e
  exact e

theorem add_derivatives {a b : ℝ → ℝ} {s : ℝ} (t : ℝ) (n : ℕ)
    (ha : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ ∞ a u) (hb : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ ∞ b u) :
    ∀ᶠ u in 𝓝 s, deriv^[n] (fun u => a u + t * b u) u = deriv^[n] a u + t * deriv^[n] b u := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ha, hb, ih.eventually_nhds] with u hu hv e
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have l := ((derivatives hu n).differentiableAt (by simp)).hasDerivAt
    have k := ((derivatives hv n).differentiableAt (by simp)).hasDerivAt
    exact ((l.fun_add (k.const_mul t)).congr_of_eventuallyEq e).deriv

omit [Finite I] in
theorem Nearby.at_label (h : Nearby r f) (i : I) (b : Bool) :
    ∀ᶠ u in 𝓝 (r i + 0), ContDiffAt ℝ ∞ (f b) u := by
  have t : Tendsto (fun u => u - r i) (𝓝 (r i + 0)) (𝓝 0) := by
    simpa using (continuousAt_id.sub (continuousAt_const (y := r i))).tendsto
      (x := r i + 0)
  filter_upwards [t.eventually h] with u hu
  simpa only [add_sub_cancel] using hu i b

theorem Realizes.line (v : Realizes r P V) (hp : Regular (patch I) P)
    (h : Allowed r f) (t : ℝ) :
    sample r (f + t • V f) 0 = sample r f 0 + t • prolong P (sample r f 0) := by
  funext j
  rcases j with ⟨i, _ | ⟨b, n⟩⟩
  · change _ = _ + t * 0
    simp [sample]
  · change deriv^[n] (fun u => f b u + t * V f b u) (r i + 0) =
      deriv^[n] (f b) (r i + 0) + t * prolong P (sample r f 0) (atJet i b n)
    rw [v.jets hp h]
    exact (add_derivatives t n (h.1.at_label i b) ((v.smooth hp h).at_label i b)).self_of_nhds

theorem Realizes.admissible (v : Realizes r P V) (hp : Regular (patch I) P) (h : Allowed r f) :
    ∀ᶠ t : ℝ in 𝓝 0, Allowed r (f + t • V f) := by
  filter_upwards [(patch I).line h.2 (prolong P (sample r f 0))] with t ht
  refine ⟨?_, by rw [v.line hp h]; exact ht⟩
  filter_upwards [h.1, v.smooth hp h] with s a b
  intro i j
  exact (a i j).add (contDiffAt_const.mul (b i j))

abbrev Config (r : I → ℝ) := {f // Allowed r f}

def observe (r : I → ℝ) (f : Config r) : (patch I).good := ⟨_, f.property.2⟩

/-- Restrict functions to actual jets of the two fields, identifying
tests that have the same values for every allowed pair of fields. -/
def restrict (r : I → ℝ) : Domain I →ₗ[ℂ] (Config r → ℂ) where
  toFun p f := p.val (observe r f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev State (r : I → ℝ) := ↥(LinearMap.range (restrict r))
def pull (r : I → ℝ) := (restrict r).rangeRestrict

def value (r : I → ℝ) (p : Config r → ℂ) (f : Pair) : ℂ := by
  classical
  exact if h : Allowed r f then p ⟨f, h⟩ else 0

theorem value_allowed (p : Config r → ℂ) (h : Allowed r f) :
    value r p f = p ⟨f, h⟩ := by simp [value, h]

/-- An actual field derivative. The extension outside the admissible set
does not affect this derivative by `Realizes.admissible`. -/
def operate (r : I → ℝ) (V : Deformation) (p : Config r → ℂ) (f : Config r) :=
  -Complex.I * deriv (fun t : ℝ => value r p (f.val + t • V f)) 0

theorem operate_restrict (v : Realizes r P V) (hp : Regular (patch I) P) (p : Domain I) :
    operate r V (restrict r p) = restrict r (momentum hp.field p) := by
  funext f
  change -Complex.I * deriv _ _ = -Complex.I * deriv
    (fun t : ℝ => extend (patch I) p.val
      (sample r f.val 0 + t • prolong P (sample r f.val 0))) 0
  apply congrArg (fun z : ℂ => -Complex.I * z)
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [v.admissible hp f.property] with t ht
  rw [value_allowed _ ht, ← v.line hp f.property t, at_good _ _ ht.2]
  rfl

/-- The derivative is a complex-linear endomorphism on the common field domain. -/
def operator (v : Realizes r P V) (hp : Regular (patch I) P) : Module.End ℂ (State r) where
  toFun p := ⟨operate r V p.val, by
    obtain ⟨u, hu⟩ := p.property
    exact ⟨momentum hp.field u, by rw [← hu, operate_restrict v hp]⟩⟩
  map_add' p q := by
    obtain ⟨u, hu⟩ := p.property
    obtain ⟨w, hw⟩ := q.property
    apply Subtype.ext
    change operate r V (p.val + q.val) = operate r V p.val + operate r V q.val
    rw [← hu, ← hw, ← map_add, operate_restrict v hp, operate_restrict v hp,
      operate_restrict v hp, map_add, map_add]
  map_smul' z p := by
    obtain ⟨u, hu⟩ := p.property
    apply Subtype.ext
    change operate r V (z • p.val) = z • operate r V p.val
    rw [← hu, ← map_smul, operate_restrict v hp, operate_restrict v hp, map_smul, map_smul]

theorem operator_pull (v : Realizes r P V) (hp : Regular (patch I) P) (p : Domain I) :
    operator v hp (pull r p) = pull r (momentum hp.field p) :=
  Subtype.ext (operate_restrict v hp p)

def frame (m : Mass) (f : Pair) (u : ℝ) : Frame.Point :=
  ⟨NullMetric.w m (f false u * f true u), deriv (f false) u, deriv (f true) u⟩

def motion (m : Mass) (X : Smear) (f : Pair) (b : Bool) (u : ℝ) :=
  component b ((frame m f u).velocity (X.N.val u) (X.S.val u))

def bracket (m : Mass) (X Y : Smear) (f : Pair) (b : Bool) (u : ℝ) :=
  let p := frame m f u
  component b (p.velocity (Frame.bracketN (X.data u) (Y.data u))
    (Frame.bracketS p.L (X.data u) (Y.data u)))

omit [Finite I] in
theorem realizes_motion (r : I → ℝ) (m : Mass) (X : Smear) :
    Realizes r (move m X) (motion m X) := fun _ _ _ _ => rfl

omit [Finite I] in
theorem realizes_bracket (r : I → ℝ) (m : Mass) (X Y : Smear) :
    Realizes r (output m X Y) (bracket m X Y) := fun _ _ _ _ => rfl

def G (r : I → ℝ) (m : Mass) (X : Smear) : Module.End ℂ (State r) :=
  operator (realizes_motion r m X) (regular_move m X)

def B (r : I → ℝ) (m : Mass) (X Y : Smear) : Module.End ℂ (State r) :=
  operator (realizes_bracket r m X Y) (regular_output m X Y)

theorem G_pull (r : I → ℝ) (m : Mass) (X : Smear) (p : Domain I) :
    G r m X (pull r p) = pull r (generator m X p) :=
  operator_pull (realizes_motion r m X) (regular_move m X) p

theorem B_pull (r : I → ℝ) (m : Mass) (X Y : Smear) (p : Domain I) :
    B r m X Y (pull r p) = pull r (result m X Y p) :=
  operator_pull (realizes_bracket r m X Y) (regular_output m X Y) p

/-- Off-shell commutator for functionals of the two actual fields near
any finite collection of spheres, with arbitrary smooth input profiles. -/
theorem algebra (m : Mass) (X Y : Smear) (ψ : State r) :
    G r m X (G r m Y ψ) - G r m Y (G r m X ψ) = Complex.I • B r m X Y ψ := by
  obtain ⟨p, ep⟩ := ψ.property
  rw [show ψ = pull r p from Subtype.ext ep.symm, G_pull, G_pull, G_pull, G_pull, B_pull,
    ← map_sub, commutator, map_smul]

def D (r : I → ℝ) (m : Mass) (S : Profile) := G r m ⟨zero, S⟩

def H (r : I → ℝ) (m : Mass) (N : Profile) := G r m ⟨N, zero⟩

def raisedMotion (m : Mass) (A : Profile) (f : Pair) (b : Bool) (u : ℝ) :=
  let p := frame m f u
  component b (p.velocity 0 (A.val u / p.L ^ 2))

omit [Finite I] in
theorem realizes_raised (r : I → ℝ) (m : Mass) (A : Profile) :
    Realizes r (displacement m (external zero) (raised m A)) (raisedMotion m A) :=
  fun _ _ _ _ => rfl

def raisedD (r : I → ℝ) (m : Mass) (A : Profile) : Module.End ℂ (State r) :=
  operator (realizes_raised r m A) (smooth_displacement m (smooth_external zero) (regular_raised m A))

theorem D_pull (r : I → ℝ) (m : Mass) (S : Profile) (p : Domain I) :
    D r m S (pull r p) = pull r (EmbeddingAlgebra.D m S p) := G_pull _ _ _ _

theorem H_pull (r : I → ℝ) (m : Mass) (N : Profile) (p : Domain I) :
    H r m N (pull r p) = pull r (EmbeddingAlgebra.H m N p) := G_pull _ _ _ _

theorem raised_pull (r : I → ℝ) (m : Mass) (A : Profile) (p : Domain I) :
    raisedD r m A (pull r p) = pull r (EmbeddingAlgebra.raisedD m A p) :=
  operator_pull (realizes_raised r m A)
    (smooth_displacement m (smooth_external zero) (regular_raised m A)) p

theorem DD (m : Mass) (S T : Profile) (ψ : State r) :
    D r m S (D r m T ψ) - D r m T (D r m S ψ) = Complex.I • D r m (wronskian S T) ψ := by
  obtain ⟨p, ep⟩ := ψ.property
  rw [show ψ = pull r p from Subtype.ext ep.symm, D_pull, D_pull, D_pull, D_pull, D_pull,
    ← map_sub, EmbeddingAlgebra.DD, map_smul]

theorem DH (m : Mass) (S N : Profile) (ψ : State r) :
    D r m S (H r m N ψ) - H r m N (D r m S ψ) = Complex.I • H r m (transport S N) ψ := by
  obtain ⟨p, ep⟩ := ψ.property
  rw [show ψ = pull r p from Subtype.ext ep.symm, H_pull, D_pull, D_pull, H_pull, H_pull,
    ← map_sub, EmbeddingAlgebra.DH, map_smul]

theorem HH (m : Mass) (N M : Profile) (ψ : State r) :
    H r m N (H r m M ψ) - H r m M (H r m N ψ) =
      Complex.I • raisedD r m (wronskian N M) ψ := by
  obtain ⟨p, ep⟩ := ψ.property
  rw [show ψ = pull r p from Subtype.ext ep.symm, H_pull, H_pull, H_pull, H_pull, raised_pull,
    ← map_sub, EmbeddingAlgebra.HH, map_smul]

/-- The sampled V coordinate detects an actual nonzero commutator. -/
theorem HH_nonzero (m : Mass) (i : I) (f : Config r) :
    let ψ := pull r (coordinate (patch I) (atJet i true 0))
    (H r m unit (H r m linear ψ) - H r m linear (H r m unit ψ)).val f ≠ 0 := by
  dsimp only
  rw [H_pull, H_pull, H_pull, H_pull, ← map_sub]
  exact EmbeddingAlgebra.HH_nonzero m i (observe r f)

#print axioms Realizes.jets
#print axioms Realizes.line
#print axioms Realizes.admissible
#print axioms operate_restrict
#print axioms algebra
#print axioms DD
#print axioms DH
#print axioms HH
#print axioms HH_nonzero
end Schwarzschild.EmbeddingAlgebra.Fields
