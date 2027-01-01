import TorusCanonicalWordTransfer
/-! # The joint path-qubit and radiation approximation -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


/-- The ideal field is evaluated at the free epoch. -/
def result (b : Trial) (l v : Word) (α : ℝ) (d : Bool)
    (s c : ℝ) (t : Reading a) (x : Fock.Space) : Fock.Space :=
  output (pair b) l v α d (Fock.flow (elapsed s c t) x)

theorem result_le (b : Trial) (l v : Word) (α : ℝ) (d : Bool)
    (s c : ℝ) (t : Reading a) (x : Fock.Space) :
    ‖result b l v α d s c t x‖ ≤ ‖x‖ := by
  have hd : ‖bias d‖ = 1 := by cases d <;> simp [bias]
  rw [result,output,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  simp only [ContinuousLinearMap.smul_apply,norm_smul,Word.norm_play,free_norm,
    circle_norm,hd,one_mul]
  linarith

theorem join_error {X Y X' Y' : ↥neutral} (hx : ‖X-X'‖ < ε/2) (hy : ‖Y-Y'‖ < ε/2) :
    ‖join X Y - join X' Y'‖ < ε := by
  change ‖join (X-X') (Y-Y')‖ < _
  refine lt_of_le_of_lt ?_ ((add_lt_add hx hy).trans_eq (add_halves ε))
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [ADM.Slice.Block.join_sq]
  nlinarith only [mul_nonneg (norm_nonneg (X-X')) (norm_nonneg (Y-Y'))]

theorem born_error {X Y : ↥neutral} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (hd : ‖X-Y‖ < ε/2) : |‖X‖^2 - ‖Y‖^2| < ε := by
  rw [sq_sub_sq,abs_mul,mul_comm,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith : ‖X‖ + ‖Y‖ ≤ 2)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hd)

/-- For open paths the target can depend on the free epoch and the field. -/
structure Agrees (W : Built P h n b) (l v : Word) (α : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) (y : ↥neutral) (ε : ℝ) : Prop where
  state : ‖circuit W l v α (join (arrived ρ w h β t y) 0) -
    join (compareAt P h β t (result b l v α true s c t x))
      (compareAt P h β t (result b l v α false s c t x))‖ < ε
  law : ∀ i : Fin 2, |ev (arrived ρ w h β t y) (effect W l v α i) -
    ‖result b l v α (i == 0) s c t x‖^2| < ε

theorem joint (hc : Calibrated P N b) (hK : IsCompact K)
    (m : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K, ‖x‖ = 1 →
      ∀ y : ↥neutral, ‖y‖ = 1 → ‖y - P.initial h x‖ ≤ h →
      ∀ l v : Word, l.length ≤ m → v.length ≤ m → peak l ≤ C → peak v ≤ C →
      ∀ α : ℝ, Agrees W l v α β t x y ε := by
  filter_upwards [robust hc hK m C (half_pos he)]
    with h hh W β hm t x hx h₁ y h₂ hy l v hl hv hp hq α
  have hs := hh W β hm t x hx y hy l v hl hv hp hq α
  constructor
  · rw [circuit_eq]
    exact join_error (hs true) (hs false)
  intro i
  have ha := born_error ((port_norm W l v α (i == 0) _).trans_eq
    (arrived_unit ρ w h β t h₂))
    (((compareAt P h β t).norm_map _).le.trans
     ((result_le b l v α (i == 0) s c t x).trans_eq h₁)) (hs _)
  rw [LinearIsometry.norm_map] at ha
  rw [born]
  exact ha

#print axioms result_le
#print axioms join_error
#print axioms born_error
#print axioms joint

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
