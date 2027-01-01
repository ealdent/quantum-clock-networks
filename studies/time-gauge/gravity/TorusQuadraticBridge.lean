import TorusQuadraticBridgeTransfer

/-! # Nonlinear clock and clipped oscillator comparison

See `Quadratic.rate` for a general quantitative input criterion,
`Quadratic.particle_rate` for an explicit count bound and
`Quadratic.strong_compact` for uniform convergence on compact sets.
This file transfers bounded operations, with possibly different incoming
and outgoing times, through any fixed finite chain of compact targets. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick.Infinite (End)

/-- The two times may agree (a Heisenberg reading), or an operation may
be referred to two different instants of the clock. -/
def pull (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (B : End) (t r : ℝ)
    (x : ↥neutral) : ↥neutral := (U r).symm (B (U t x))

theorem pull_contract (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) {B : End} (hb : ‖B‖ ≤ 1)
    (t r : ℝ) (x y : ↥neutral) :
    ‖pull U B t r x - pull U B t r y‖ ≤ ‖x-y‖ := by
  rw [pull,pull,← map_sub,LinearIsometryEquiv.norm_map,← map_sub,← map_sub]
  exact ((B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)).trans_eq
    ((U t).norm_map _)

/-- Transfer a word of contractions. Only the *targets* need to belong
to the compact set. The actual intermediate states are arbitrary. -/
theorem word (w : Window u a) (ρ : TorusQuantum.Width) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      let U := clockU (atPlanck β h) ρ w
      let V := evolution (atPlanck β h) ρ w
      ∀ (n : ℕ) (t r : ℕ → ℝ) (B : ℕ → End) (x y : ℕ → ↥neutral),
        (∀ j ≤ n, y j ∈ K) →
        (∀ j < n, |t j| ≤ a ∧ |r j| ≤ a ∧ ‖B j‖ ≤ 1 ∧
          x (j+1) = pull U (B j) (t j) (r j) (x j)) →
        ‖x n - y n‖ ≤ ‖x 0-y 0‖ +
          ∑ j ∈ Finset.range n, (‖pull V (B j) (t j) (r j) (y j) - y (j+1)‖ + ε) := by
  filter_upwards [transfer w ρ hK he] with h hh β hm U V n t r B x y hy hx
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ht,hr,hB,hx'⟩ := hx n (Nat.lt_succ_self _)
    have h1 := ih (fun j hj => hy j (Nat.le_succ_of_le hj))
      (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    have h2 := hh β hm _ (hy n (Nat.le_succ n)) _ (hy (n+1) le_rfl) _ _ ht hr _ hB
    let f := pull U (B n) (t n) (r n)
    have hz := dist_triangle (f (x n)) (f (y n)) (y (n+1))
    simp only [dist_eq_norm] at hz
    rw [hx',Finset.sum_range_succ,← add_assoc]
    exact hz.trans (add_le_add ((pull_contract U hB _ _ _ _).trans h1) h2.le)

#print axioms comparison
#print axioms remove_regulator
#print axioms uncut
#print axioms rate
#print axioms particle_rate
#print axioms all_particles
#print axioms strong_compact
#print axioms word
end ADM.Quantum.Osgood.Quadratic
