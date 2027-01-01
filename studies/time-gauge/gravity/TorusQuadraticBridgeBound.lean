import TorusQuadraticBridgeCompare

/-! A finite-window norm estimate under only a launch moment bound. -/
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

open Noise (meter loadEnergy)
variable {p : ℝ} {x : ↥neutral}

def reference (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (L p : ℝ) (t : ℝ) := flow β ρ w (modes L) (p^2) t

theorem load_initial (hx : ‖x‖ ≤ 1)
    (he : square (meter β ρ w 0) x.val ≤ p^36) :
    loadEnergy β ρ w x 0 ≤ p^18 := by
  rw [loadEnergy,fock_start]
  let G := meter β ρ w 0
  have hz : expect G.op x.val ≤ ‖G.op x.val‖ := (le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx)))
  refine hz.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
  rw [← pow_mul]
  exact (op_square_le G x.val).trans he

theorem cost_initial (L : ℝ) (hu : p ≤ 1) (hp : 0 ≤ p) (x : Fock AllMode) :
    square (cost β ρ w (modes L) (p^2) 0) x ≤ square (meter β ρ w 0) x := by
  refine square_mono (fun z => ?_) x
  rw [cost_value,Noise.meter_value]
  exact (cut_bounds L (Noise.point_mem β ρ w (show |(0:ℝ)| ≤ a by
    rw [abs_zero]; exact w.pos.le) z) (sq_nonneg p) (pow_le_one₀ hp hu)).1

theorem form_control (w : Window u a) (ρ : TorusQuantum.Width) {A C : ℝ}
    (hA : 0 < A) (hC : 0 < C) :
    ∃ D > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L p : ℝ, 1 ≤ L → 0 < p → p ≤ 1 → β.hbar * L ≤ p^18 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → square (meter β ρ w 0) x.val ≤ p^36 →
      ∀ r, |r| ≤ a → ∀ v : Fock AllMode, ‖v‖ ≤ 1 →
        expect (meter β ρ w r).op v ≤ A * loadEnergy β ρ w x 0 →
        let y := state β ρ w (modes L) (p^2) x r
        ∀ q : ℝ, p^17 * q ≤ C * (p^18 * expect (meter β ρ w r).op v +
          2 * square (cost β ρ w (modes L) (p^2) r) y +
          p^36 * (‖v‖^2 + (1+2*(tailBound s a)^2) * ‖y‖^2)) →
        q ≤ D * p^19 := by
  obtain ⟨B,hB,h2⟩ := cost_growth w ρ
  let D := C*(A+4*B+2+2*(tailBound s a)^2)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro β hm L p hL hp hu hb x hx he r h v hn h1 y q h3
  have hq : expect (meter β ρ w r).op v ≤ A*p^18 :=
    h1.trans (mul_le_mul_of_nonneg_left (load_initial hx he) hA.le)
  have hc : square (cost β ρ w (modes L) (p^2) r) y ≤ B*(p^36+p^36) := by
    refine (h2 β hm (modes L) L (p^2) hL (fun i hi => (modes_iff i _).mp hi)
      (sq_nonneg p) (pow_le_one₀ hp.le hu) x hx r h).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((cost_initial L hu hp.le x.val).trans he) ?_) hB.le)
    exact (pow_le_pow_left₀ (mul_nonneg β.hbar_pos.le (zero_le_one.trans hL)) hb 2).trans_eq
      (by rw [← pow_mul])
  have hv : ‖v‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hn
  have hy : ‖y‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    ((state_norm β ρ w (modes L) (p^2) x r).trans_le hx)
  apply le_of_mul_le_mul_left _ (pow_pos hp 17)
  refine (h3).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hq (pow_nonneg hp.le 18))
    (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2 by norm_num)))
    (mul_le_mul_of_nonneg_left (add_le_add hv
      (mul_le_mul_of_nonneg_left hy (by positivity)))
      (pow_nonneg hp.le 36))) hC.le).trans_eq ?_
  unfold D
  ring

theorem comparison (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L p : ℝ, 1 ≤ L → 0 < p → p ≤ 1 → exp (-L) ≤ p^19 → β.hbar * L ≤ p^18 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → square (meter β ρ w 0) x.val ≤ p^36 →
      ∀ t, |t| ≤ a → β.hbar * ‖clockU β ρ w t x - reference β ρ w L p t x‖^2 ≤
        C * |t| * p^19 := by
  obtain ⟨A,hA,h1⟩ := Pair.energy_growth w ρ
  obtain ⟨C,hC,h3⟩ := matrix_comparison w
  obtain ⟨D,hD,hd⟩ := form_control w ρ hA hC
  refine ⟨2*D,by positivity,?_⟩
  intro β hm L p hL hp hu ht hb x hx he t hr
  refine (compare (S:=modes L) (l:=p^2) (β:=β) (ρ:=ρ) (w:=w)
    hx hr (R:=D*p^19) ?_).trans_eq (by ring)
  intro r h
  exact hd β hm L p hL hp hu hb x hx he r h (fockPath β ρ w x r)
    ((actual_norm _ _ _ _ _).trans_le hx) (h1 β hm x hx r h) _ (h3 β ρ L p r hp.le hu ht h _ _)

#print axioms load_initial
#print axioms cost_initial
#print axioms form_control
#print axioms comparison
end ADM.Quantum.Osgood.Quadratic
