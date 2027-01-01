import TorusCanonicalCausalRate

/-! # Physical consequences inside and outside the tested cone -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

variable {M : Measurement s c a} {N N' : ℝ → ℕ}

/-- A single estimate controls a commutator, a signed fringe, and a positive
detection probability. All are physical finite-resolution quantities. -/
structure Detected (U V : End) (x : ↥neutral) (r : ℝ) : Prop where
  zero : IsPOVM (effect U V 1)
  quarter : IsPOVM (effect U V Complex.I)
  commutator : r < ‖(U*V - V*U) x‖
  signed : r < |fringe U V Complex.I x|
  count : r^2/4 < ev x (effect U V 1 1)

theorem Report.detect {U V : End} {ω : ℂ} {x : ↥neutral} {r : ℝ}
    (H : Report U V ω x ε) (hx : ‖x‖ = 1) (hr : 0 < r)
    (he : 2*ε ≤ r) (hw : 2*r ≤ |ω.im|) : Detected U V x r := by
  have hi := Complex.abs_im_le_norm (ω - 1)
  rw [Complex.sub_im,Complex.one_im,sub_zero] at hi
  have hgap : r < ‖(U*V - V*U) x‖ := by
    linarith [(abs_lt.mp (H.commutator hx)).1]
  refine ⟨H.povm (norm_one (α:=ℂ)),H.povm Complex.norm_I,hgap,?_,?_⟩
  · have hh := (abs_sub_abs_le_abs_sub ω.im (fringe U V Complex.I x))
    rw [abs_sub_comm ω.im] at hh
    linarith [H.imag_part hx]
  rw [dark_port,one_smul]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hgap hr.le (by decide)) (by norm_num)

theorem spacelike (hp : M.Fires p b N) (hq : M.Fires q d N') (C : ℝ)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K,
      ∀ r t : Reading a, ∀ y ∈ Z, ∀ z ∈ Z,
      δ + σ + |epoch s c t - epoch s c r| / 2 < chord y z →
      ∀ l j : ℝ, |l| ≤ C → |j| ≤ C →
      let U := M.fire (N h) p b y h β r l
      let V := M.fire (N' h) q d z h β t j
      IsPOVM (effect U V 1) ∧ ‖(U*V - V*U) (M.state h x)‖ < ε ∧
        ev (M.state h x) (effect U V 1 1) < ε^2/4 := by
  filter_upwards [uniform hp hq C hZ hK he] with h H β hm x hx r t y hy z hz hs l j hl hj
  have R := H β hm x hx r t y hy z hz l j hl hj
  rw [outside hs] at R
  exact ⟨R.povm (norm_one (α:=ℂ)),R.dark⟩

/-- Fixed strengths suffice. On any compact family the physical signals
are uniformly separated from zero for time gaps bounded away from zero
inside one universal small-time window. -/
theorem timelike (hp : M.Fires p b N) (hq : M.Fires q b N') {l j : ℝ}
    (hl : l ≠ 0) (hj : j ≠ 0) :
    ∃ D > (0:ℝ), ∃ L > (0:ℝ), ∀ {Z : Set X} {K : Set Fock.Space} {e : ℝ},
      IsCompact Z → IsCompact K → 0 < e →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ r t : Reading a, ∀ y ∈ Z,
      let τ := |epoch s c t - epoch s c r|
      e ≤ τ → τ < D →
      Detected (M.fire (N h) p b y h β r l) (M.fire (N' h) q b y h β t j)
        (M.state h x) (L*τ) := by
  obtain ⟨D,hD,hw⟩ := linear_window p q b hl hj
  let L := |slope p q b l j| / 4
  have hL : 0 < L := div_pos (abs_pos.mpr (slope_ne p q b hl hj)) (by norm_num)
  refine ⟨D,hD,L,hL,fun {Z K e} hZ hK he => ?_⟩
  filter_upwards [uniform hp hq (max |l| |j|) hZ hK (half_pos (mul_pos hL he))] with
    h H β hm x hx hx1 r t y hy
  intro τ ht ht'
  have R := H β hm x hx r t y hy y hy l j (le_max_left _ _) (le_max_right _ _)
  refine R.detect ((M.state h).norm_map x |>.trans hx1) (mul_pos hL (he.trans_le ht)) ?_ ?_
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left ht hL.le
  rw [same_center]
  refine le_trans ?_ (hw _ (he.trans_le ht) ht').le
  unfold L τ
  exact le_of_eq (by ring)

/-- For any fixed nonzero signal one may instead set the comparison phase
to −1 by adjusting a pulse strength. The resulting port is asymptotically
certain, with a quadratic bound on its failure probability. -/
theorem tuned (hp : M.Fires p b N) (hq : M.Fires q d N')
    {l : ℝ} (hl : l ≠ 0) {r t : Reading a} {y z : X}
    (hs : signal p q b d s c r t y z ≠ 0) (hK : IsCompact K) (he : 0 < ε) :
    let j := -π/(l*(signal p q b d s c r t y z).im)
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 →
      let U := M.fire (N h) p b y h β r l
      let V := M.fire (N' h) q d z h β t j
      IsPOVM (effect U V 1) ∧ 2 - ε < ‖(U*V - V*U) (M.state h x)‖ ∧
        1 - ε^2/4 < ev (M.state h x) (effect U V 1 1) := by
  intro j
  filter_upwards [uniform hp hq (max |l| |j|) (isCompact_singleton (x:=z) |>.insert y) hK he]
    with h H β hm x hx hx1
  have R := H β hm x hx r t y (by simp) z (by simp) l j (le_max_left _ _) (le_max_right _ _)
  unfold j at R
  rw [tune hs hl] at R
  exact ⟨R.povm (norm_one (α:=ℂ)),R.bright ((M.state h).norm_map x |>.trans hx1)⟩

#print axioms Report.detect
#print axioms spacelike
#print axioms timelike
#print axioms tuned

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
