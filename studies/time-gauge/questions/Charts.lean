import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.OpenPartialHomeomorph

/- Spaces of any shape, described by charts, and small moves of them. -/
namespace Charts
open Set Filter
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

section flat

/-- The identity together with a map onto one direction can be undone, unless it kills this direction. -/
theorem undone (ℓ : E →L[ℝ] ℝ) (v : E) (h : 1 + ℓ v ≠ 0) : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + ℓ.smulRight v := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id ℝ E + ℓ.smulRight v) (ContinuousLinearMap.id ℝ E - ((1 + ℓ v)⁻¹ • ℓ).smulRight v) (fun x => ?_) (fun x => ?_), ?_⟩
  · show x + ℓ x • v - ((1 + ℓ v)⁻¹ * ℓ (x + ℓ x • v)) • v = x
    have : ℓ x - (1 + ℓ v)⁻¹ * ℓ (x + ℓ x • v) = 0 := by rw [map_add, map_smul, smul_eq_mul]; field_simp; ring
    rw [add_sub_assoc, ← sub_smul, this, zero_smul, add_zero]
  · show x - ((1 + ℓ v)⁻¹ * ℓ x) • v + ℓ (x - ((1 + ℓ v)⁻¹ * ℓ x) • v) • v = x
    have : -((1 + ℓ v)⁻¹ * ℓ x) + ℓ (x - ((1 + ℓ v)⁻¹ * ℓ x) • v) = 0 := by rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring
    have e : ∀ a b : ℝ, x - a • v + b • v = x + (-a + b) • v := fun a b => by rw [add_smul, neg_smul]; abel
    rw [e, this, zero_smul, add_zero]
  · ext x; rfl

/-- **A small push.** Pushing each point `y` by `u y` along one direction is a move of the whole space, if `u` changes slowly. -/
theorem push [CompleteSpace E] {u : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L u) {v : E} (small : L * ‖v‖ < 1) : ∃ ψ : E ≃ₜ E, ∀ y, ψ y = y + u y • v := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨Homeomorph.refl E, fun y => Subsingleton.elim _ _⟩
  have a : ApproximatesLinearOn (fun y => y + u y • v) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ (L * ‖v‖₊) := by
    intro x _ y _
    have e : x + u x • v - (y + u y • v) - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (x - y) = (u x - u y) • v := by
      rw [sub_smul]; show x + u x • v - (y + u y • v) - (x - y) = _; abel
    rw [e, norm_smul]
    have := hL.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    push_cast
    calc ‖u x - u y‖ * ‖v‖ ≤ L * ‖x - y‖ * ‖v‖ := by gcongr
      _ = L * ‖v‖ * ‖x - y‖ := by ring
  refine ⟨a.toHomeomorph _ (Or.inr ?_), fun y => rfl⟩
  have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := NNReal.eq (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E))
  rw [this, inv_one, ← NNReal.coe_lt_coe]
  push_cast; exact small

/-- The push and the way back are smooth. -/
theorem push_smooth [CompleteSpace E] (one : 1 ≤ n) {u : E → ℝ} (hu : ContDiff ℝ n u) {L : ℝ≥0} (hL : LipschitzWith L u) {v : E} (small : L * ‖v‖ < 1) {ψ : E ≃ₜ E} (h : ∀ y, ψ y = y + u y • v) : ContDiff ℝ n ψ ∧ ContDiff ℝ n ψ.symm := by
  have e : (ψ : E → E) = fun y => y + u y • v := funext h
  have s : ContDiff ℝ n ψ := by rw [e]; exact contDiff_id.add (hu.smul contDiff_const)
  have d : ∀ y, ∃ e : E ≃L[ℝ] E, HasFDerivAt ψ (e : E →L[ℝ] E) y := fun y => by
    have b : ‖fderiv ℝ u y v‖ < 1 := ((fderiv ℝ u y).le_opNorm v).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg v)) small)
    obtain ⟨g, hg⟩ := undone (fderiv ℝ u y) v (by rw [Real.norm_eq_abs, abs_lt] at b; linarith)
    refine ⟨g, ?_⟩
    rw [hg, e]
    exact (hasFDerivAt_id y).add (((hu.differentiable one y).hasFDerivAt).smul_const v)
  choose g hg using d
  exact ⟨s, ψ.contDiff_symm hg s⟩

/-- **A function that varies is a coordinate.** Near a point where the slope of `M` is not zero, there are coordinates in which `M` is a straight function. -/
theorem straight [CompleteSpace E] (one : 1 ≤ n) {M : E → ℝ} {O : Set E} (hO : IsOpen O) (hM : ∀ y ∈ O, ContDiffAt ℝ n M y) {p : E} (hp : p ∈ O) (slope : fderiv ℝ M p ≠ 0) :
    ∃ (Φ : OpenPartialHomeomorph E E) (ℓ : E →L[ℝ] ℝ) (v : E), p ∈ Φ.source ∧ Φ.source ⊆ O ∧ ℓ v = 1 ∧ (∀ y ∈ Φ.source, ContDiffAt ℝ n Φ y) ∧ (∀ y ∈ Φ.target, ContDiffAt ℝ n Φ.symm y) ∧ ∀ y ∈ Φ.source, ℓ (Φ y) = M y := by
  set ℓ := fderiv ℝ M p with hℓ
  obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by by_contra q; push_neg at q; exact slope (ContinuousLinearMap.ext q)
  let v := (ℓ w)⁻¹ • w
  have hv : ℓ v = 1 := by show ℓ ((ℓ w)⁻¹ • w) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  let F : E → E := fun y => y + (M y - ℓ y) • v
  have sF : ∀ y ∈ O, ContDiffAt ℝ n F y := fun y hy => contDiffAt_id.add (((hM y hy).sub ℓ.contDiff.contDiffAt).smul contDiffAt_const)
  have dF : ∀ y ∈ O, HasFDerivAt F (ContinuousLinearMap.id ℝ E + (fderiv ℝ M y - ℓ).smulRight v) y := fun y hy =>
    (hasFDerivAt_id y).add ((((hM y hy).differentiableAt one).hasFDerivAt.sub ℓ.hasFDerivAt).smul_const v)
  have st : HasStrictFDerivAt F ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p := by
    have := (sF p hp).hasStrictFDerivAt' (dF p hp) one
    have z : ContinuousLinearMap.id ℝ E + (fderiv ℝ M p - ℓ).smulRight v = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
      ext x; simp [hℓ]
    rwa [z] at this
  let O' : Set E := O ∩ (fun y => fderiv ℝ M y v) ⁻¹' {0}ᶜ
  have oO' : IsOpen O' := by
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) hO isOpen_compl_singleton
    exact ((((hM y hy).fderiv_right (m := 0) (by simpa using one)).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have pO' : p ∈ O' := ⟨hp, by show ¬ (fderiv ℝ M p v = 0); rw [← hℓ, hv]; exact one_ne_zero⟩
  let G := st.toOpenPartialHomeomorph F
  let Φ := G.restrOpen O' oO'
  have src : Φ.source = G.source ∩ O' := rfl
  have co : ∀ y, Φ y = F y := fun y => rfl
  refine ⟨Φ, ℓ, v, ⟨st.mem_toOpenPartialHomeomorph_source, pO'⟩, fun y hy => hy.2.1, hv, fun y hy => sF y hy.2.1, fun y hy => ?_, fun y hy => ?_⟩
  · have hs := Φ.map_target hy
    obtain ⟨e, he⟩ := undone (fderiv ℝ M (Φ.symm y) - ℓ) v (by
      rw [ContinuousLinearMap.sub_apply, hv, add_sub_cancel]; exact hs.2.2)
    exact Φ.contDiffAt_symm hy (f₀' := e) (by rw [he]; exact dF _ hs.2.1) (sF _ hs.2.1)
  · rw [co]
    show ℓ (y + (M y - ℓ y) • v) = M y
    rw [map_add, map_smul, hv, smul_eq_mul]; ring

end flat

section carry
variable {X : Type*} [TopologicalSpace X] [T2Space X] {c : OpenPartialHomeomorph X E} {K : Set E}

/-- A move of the flat space that leaves everything outside `K` in place. -/
def Inside (K : Set E) (ψ : E ≃ₜ E) : Prop := ∀ y, y ∉ K → ψ y = y

omit [NormedSpace ℝ E] in
theorem Inside.symm {ψ : E ≃ₜ E} (h : Inside K ψ) : Inside K ψ.symm := fun y hy => by
  conv_lhs => rw [← h y hy]
  exact ψ.symm_apply_apply y

omit [NormedSpace ℝ E] in
theorem Inside.into {ψ : E ≃ₜ E} (h : Inside K ψ) {T : Set E} (KT : K ⊆ T) {y : E} (hy : y ∈ T) : ψ y ∈ T := by
  by_cases k : y ∈ K
  · by_contra q
    have := ψ.injective (h (ψ y) fun k' => q (KT k'))
    exact q (by rw [this]; exact hy)
  · rwa [h y k]

open Classical in
/-- The move `ψ` of the chart, done in the space `X`. -/
noncomputable def lay (c : OpenPartialHomeomorph X E) (ψ : E ≃ₜ E) (p : X) : X := if p ∈ c.source then c.symm (ψ (c p)) else p

omit [T2Space X] in
omit [NormedSpace ℝ E] in
theorem lay_on (ψ : E ≃ₜ E) {p : X} (hp : p ∈ c.source) : lay c ψ p = c.symm (ψ (c p)) := if_pos hp

omit [T2Space X] in
omit [NormedSpace ℝ E] in
theorem lay_off {ψ : E ≃ₜ E} (h : Inside K ψ) {p : X} (hp : p ∉ c.symm '' K) : lay c ψ p = p := by
  by_cases s : p ∈ c.source
  · have : c p ∉ K := fun k => hp ⟨c p, k, c.left_inv s⟩
    rw [lay_on ψ s, h _ this, c.left_inv s]
  · exact if_neg s

omit [T2Space X] in
omit [NormedSpace ℝ E] in
theorem lay_back {ψ : E ≃ₜ E} (h : Inside K ψ) (KT : K ⊆ c.target) (p : X) : lay c ψ.symm (lay c ψ p) = p := by
  by_cases s : p ∈ c.source
  · have t := h.into KT (c.map_source s)
    rw [lay_on ψ s, lay_on _ (c.map_target t), c.right_inv t, ψ.symm_apply_apply, c.left_inv s]
  · have e : lay c ψ p = p := if_neg s
    rw [e]; exact if_neg s

omit [NormedSpace ℝ E] in
theorem closed (hK : IsCompact K) (KT : K ⊆ c.target) : IsClosed (c.symm '' K) := (hK.image_of_continuousOn (c.continuousOn_symm.mono KT)).isClosed

omit [NormedSpace ℝ E] in
theorem lay_cont {ψ : E ≃ₜ E} (h : Inside K ψ) (hK : IsCompact K) (KT : K ⊆ c.target) : Continuous (lay c ψ) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases s : p ∈ c.source
  · have t := h.into KT (c.map_source s)
    have e : lay c ψ =ᶠ[𝓝 p] fun q => c.symm (ψ (c q)) := by filter_upwards [c.open_source.mem_nhds s] with q hq using lay_on ψ hq
    refine ContinuousAt.congr ?_ e.symm
    exact ContinuousAt.comp (f := fun q => ψ (c q)) (c.continuousAt_symm t) (ψ.continuous.continuousAt.comp (c.continuousAt s))
  · have o : p ∉ c.symm '' K := by rintro ⟨y, hy, rfl⟩; exact s (c.map_target (KT hy))
    have e : lay c ψ =ᶠ[𝓝 p] fun q => q := by filter_upwards [(closed hK KT).isOpen_compl.mem_nhds o] with q hq using lay_off h hq
    exact continuousAt_id.congr e.symm

/-- **A move of one patch is a move of the whole space**, whatever the shape of this space. -/
noncomputable def carry (c : OpenPartialHomeomorph X E) (ψ : E ≃ₜ E) (h : Inside K ψ) (hK : IsCompact K) (KT : K ⊆ c.target) : X ≃ₜ X where
  toFun := lay c ψ
  invFun := lay c ψ.symm
  left_inv := lay_back h KT
  right_inv := fun p => by have := lay_back h.symm KT p; rwa [Homeomorph.symm_symm] at this
  continuous_toFun := lay_cont h hK KT
  continuous_invFun := lay_cont h.symm hK KT

/-- Charts that cover the space and agree smoothly with each other. -/
structure Atlas (A : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) : Prop where
  cover : ∀ p, ∃ c ∈ A, p ∈ c.source
  agree : ∀ c ∈ A, ∀ d ∈ A, ∀ y ∈ c.target, c.symm y ∈ d.source → ContDiffAt ℝ n (fun y => d (c.symm y)) y

/-- A smooth function on the space. -/
def Smooth (A : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (f : X → ℝ) : Prop := ∀ c ∈ A, ∀ y ∈ c.target, ContDiffAt ℝ n (fun y => f (c.symm y)) y

/-- A smooth map of the space to itself. -/
def Maps (A : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (φ : X → X) : Prop := ∀ c ∈ A, ∀ d ∈ A, ∀ y ∈ c.target, φ (c.symm y) ∈ d.source → ContDiffAt ℝ n (fun y => d (φ (c.symm y))) y

/-- A smooth move of space: smooth there and back. -/
def Move (A : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (φ : X ≃ₜ X) : Prop := Maps A n φ ∧ Maps A n φ.symm

/-- **A smooth path of moves that starts with no move at all.** The place where a point is moved to depends smoothly on the point and on the amount `r`, for small `r`, and all points outside some compact piece of space stay in place. -/
structure Path (A : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (φ : ℝ → X ≃ₜ X) : Prop where
  start : ∀ p, φ 0 p = p
  moves : ∀ r, Move A n (φ r)
  piece : ∃ K : Set X, IsCompact K ∧ ∀ r, ∀ p ∉ K, φ r p = p
  smooth : ∃ δ > 0, ∀ c ∈ A, ∀ d ∈ A, ∀ r, |r| < δ → ∀ y ∈ c.target, φ r (c.symm y) ∈ d.source → ContDiffAt ℝ n (fun q : ℝ × E => d (φ q.1 (c.symm q.2))) (r, y)

/-- A chart that agrees with those of the atlas. -/
def Fits (A : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (c : OpenPartialHomeomorph X E) : Prop :=
  ∀ d ∈ A, (∀ y ∈ c.target, c.symm y ∈ d.source → ContDiffAt ℝ n (fun y => d (c.symm y)) y) ∧ ∀ y ∈ d.target, d.symm y ∈ c.source → ContDiffAt ℝ n (fun y => c (d.symm y)) y

variable {A : Set (OpenPartialHomeomorph X E)}

omit [T2Space X] in
theorem Atlas.fits (a : Atlas A n) (hc : c ∈ A) : Fits A n c := fun d hd => ⟨a.agree c hc d hd, a.agree d hd c hc⟩

/-- What is smooth in the chart is smooth in the space. -/
theorem lay_smooth (a : Atlas A n) (hc : Fits A n c) {ψ : ℝ → E ≃ₜ E} (h : ∀ r, Inside K (ψ r)) (hK : IsCompact K) (KT : K ⊆ c.target) {r : ℝ} (hψ : ∀ y, ContDiffAt ℝ n (fun q : ℝ × E => ψ q.1 q.2) (r, y))
    {d d' : OpenPartialHomeomorph X E} (hd : d ∈ A) (hd' : d' ∈ A) {y : E} (hy : y ∈ d.target) (hp : lay c (ψ r) (d.symm y) ∈ d'.source) : ContDiffAt ℝ n (fun q : ℝ × E => d' (lay c (ψ q.1) (d.symm q.2))) (r, y) := by
  have cd : ContinuousAt (fun q : ℝ × E => d.symm q.2) (r, y) := ContinuousAt.comp (f := fun q : ℝ × E => q.2) (d.continuousAt_symm hy) continuousAt_snd
  by_cases s : d.symm y ∈ c.source
  · have t := (h r).into KT (c.map_source s)
    rw [lay_on _ s] at hp
    have e : (fun q : ℝ × E => d' (lay c (ψ q.1) (d.symm q.2))) =ᶠ[𝓝 (r, y)] fun q => d' (c.symm (ψ q.1 (c (d.symm q.2)))) := by
      filter_upwards [cd.preimage_mem_nhds (c.open_source.mem_nhds s)] with q hq
      rw [lay_on _ hq]
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    have h1 : ContDiffAt ℝ n (fun q : ℝ × E => (q.1, c (d.symm q.2))) (r, y) := contDiffAt_fst.prodMk (ContDiffAt.comp (r, y) (g := fun y => c (d.symm y)) ((hc d hd).2 y hy s) contDiffAt_snd)
    have h2 : ContDiffAt ℝ n (fun q : ℝ × E => ψ q.1 (c (d.symm q.2))) (r, y) := ContDiffAt.comp (r, y) (g := fun q : ℝ × E => ψ q.1 q.2) (f := fun q : ℝ × E => (q.1, c (d.symm q.2))) (hψ _) h1
    exact ContDiffAt.comp (r, y) (g := fun y => d' (c.symm y)) (f := fun q : ℝ × E => ψ q.1 (c (d.symm q.2))) ((hc d' hd').1 _ t hp) h2
  · have o : d.symm y ∉ c.symm '' K := by rintro ⟨z, hz, e⟩; exact s (by rw [← e]; exact c.map_target (KT hz))
    rw [lay_off (h r) o] at hp
    have e : (fun q : ℝ × E => d' (lay c (ψ q.1) (d.symm q.2))) =ᶠ[𝓝 (r, y)] fun q => d' (d.symm q.2) := by
      filter_upwards [cd.preimage_mem_nhds ((closed hK KT).isOpen_compl.mem_nhds o)] with q hq
      rw [lay_off (h q.1) hq]
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact ContDiffAt.comp (r, y) (g := fun y => d' (d.symm y)) (a.agree d hd d' hd' y hy hp) contDiffAt_snd

theorem carry_maps (a : Atlas A n) (hc : Fits A n c) {ψ : E ≃ₜ E} (h : Inside K ψ) (hK : IsCompact K) (KT : K ⊆ c.target) (hψ : ContDiff ℝ n ψ) : Maps A n (lay c ψ) := fun d hd d' hd' y hy hp =>
  ContDiffAt.comp (f := fun y : E => ((0 : ℝ), y)) (g := fun q : ℝ × E => d' (lay c ψ (d.symm q.2))) y
    (lay_smooth a hc (ψ := fun _ => ψ) (r := 0) (fun _ => h) hK KT (fun _ => (hψ.comp contDiff_snd).contDiffAt) hd hd' hy hp) (contDiffAt_const.prodMk contDiffAt_id)

theorem carry_move (a : Atlas A n) (hc : Fits A n c) {ψ : E ≃ₜ E} (h : Inside K ψ) (hK : IsCompact K) (KT : K ⊆ c.target) (hψ : ContDiff ℝ n ψ ∧ ContDiff ℝ n ψ.symm) : Move A n (carry c ψ h hK KT) :=
  ⟨carry_maps a hc h hK KT hψ.1, carry_maps a hc h.symm hK KT hψ.2⟩

open Classical in
/-- A function on the chart that is zero outside `K`, as a function on the space. -/
noncomputable def lift (c : OpenPartialHomeomorph X E) (u : E → ℝ) (p : X) : ℝ := if p ∈ c.source then u (c p) else 0

open Classical in
/-- A function on the space, seen in the chart. -/
noncomputable def lower (c : OpenPartialHomeomorph X E) (g : X → ℝ) (y : E) : ℝ := if y ∈ c.target then g (c.symm y) else 0

omit [T2Space X] in
omit [NormedSpace ℝ E] in
theorem lift_off {u : E → ℝ} (h : ∀ y ∉ K, u y = 0) {p : X} (hp : p ∉ c.symm '' K) : lift c u p = 0 := by
  unfold lift
  split_ifs with s
  · exact h _ fun k => hp ⟨c p, k, c.left_inv s⟩
  · rfl

theorem lift_smooth (hc : Fits A n c) {u : E → ℝ} (hu : ContDiff ℝ n u) (h : ∀ y ∉ K, u y = 0) (hK : IsCompact K) (KT : K ⊆ c.target) : Smooth A n (lift c u) := fun d hd y hy => by
  by_cases s : d.symm y ∈ c.source
  · have e : (fun y => lift c u (d.symm y)) =ᶠ[𝓝 y] fun y => u (c (d.symm y)) := by
      filter_upwards [(d.continuousAt_symm hy).preimage_mem_nhds (c.open_source.mem_nhds s)] with q hq using if_pos hq
    exact (hu.contDiffAt.comp y ((hc d hd).2 y hy s)).congr_of_eventuallyEq e
  · have o : d.symm y ∉ c.symm '' K := by rintro ⟨z, hz, e⟩; exact s (by rw [← e]; exact c.map_target (KT hz))
    have e : (fun y => lift c u (d.symm y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(d.continuousAt_symm hy).preimage_mem_nhds ((closed hK KT).isOpen_compl.mem_nhds o)] with q hq using lift_off h hq
    exact contDiffAt_const.congr_of_eventuallyEq e

omit [T2Space X] in
omit [NormedSpace ℝ E] in
theorem lower_on {g : X → ℝ} {y : E} (hy : y ∈ c.target) : lower c g y = g (c.symm y) := if_pos hy

omit [T2Space X] in
omit [NormedSpace ℝ E] in
theorem lower_off {g : X → ℝ} (h : ∀ p ∉ c.symm '' K, g p = 0) (KT : K ⊆ c.target) {y : E} (hy : y ∉ K) : lower c g y = 0 := by
  unfold lower
  split_ifs with t
  · refine h _ ?_
    rintro ⟨z, hz, e⟩
    exact hy (by rwa [← c.symm.injOn (KT hz) t e])
  · rfl

omit [T2Space X] in
theorem lower_smooth (a : Atlas A n) (hc : Fits A n c) {g : X → ℝ} (hg : Smooth A n g) (h : ∀ p ∉ c.symm '' K, g p = 0) (hK : IsCompact K) (KT : K ⊆ c.target) : ContDiff ℝ n (lower c g) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases t : y ∈ c.target
  · obtain ⟨d, hd, s⟩ := a.cover (c.symm y)
    have e : lower c g =ᶠ[𝓝 y] fun y => g (d.symm (d (c.symm y))) := by
      filter_upwards [c.open_target.mem_nhds t, (c.continuousAt_symm t).preimage_mem_nhds (d.open_source.mem_nhds s)] with q hq hq'
      rw [lower_on hq, d.left_inv hq']
    exact (ContDiffAt.comp y (g := fun y => g (d.symm y)) (f := fun y => d (c.symm y)) (hg d hd _ (d.map_source s)) ((hc d hd).1 y t s)).congr_of_eventuallyEq e
  · have e : lower c g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun k => t (KT k)] with q hq using lower_off h KT hq
    exact contDiffAt_const.congr_of_eventuallyEq e

omit [T2Space X] in
omit [NormedSpace ℝ E] in
theorem lift_lower {g : X → ℝ} (h : ∀ p ∉ c.symm '' K, g p = 0) (KT : K ⊆ c.target) (p : X) : lift c (lower c g) p = g p := by
  unfold lift lower
  split_ifs with s t
  · rw [c.left_inv s]
  · exact absurd (c.map_source s) t
  · refine (h p ?_).symm
    rintro ⟨y, hy, rfl⟩
    exact s (c.map_target (KT hy))

end carry

#print axioms push_smooth
#print axioms straight
#print axioms carry_move
#print axioms lift_smooth
#print axioms lower_smooth
end Charts
