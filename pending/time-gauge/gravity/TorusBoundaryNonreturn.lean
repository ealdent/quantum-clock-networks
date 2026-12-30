import TorusBoundaryAction
import TorusTomography

/-! # Distinct scales have distinct physical channels -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open Function (update)
variable {r t σ κ : ℝ} {i j k : Site}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem update_unit {U : Site → ℝ} (hu : ∀ l, (U l)^2 = 1) (i : Site) {x : ℝ} (hx : x^2 = 1)
    (l : Site) : (update U i x l)^2 = 1 := by
  by_cases h : l = i
  · subst l; simpa using hx
  · simpa [h] using hu l

theorem one_unit (k : Site) {x : ℝ} (hx : x^2 = 1) (l : Site) : (oneAt k x l)^2 = 1 :=
  update_unit (U:=fun _ => 1) (fun _ => one_pow _) k hx l

theorem three_unit (i j k : Site) {x y : ℝ} (hx : x^2 = 1) (hy : y^2 = 1)
    (l : Site) : (threeAt i j k x y 1 l)^2 = 1 :=
  update_unit (update_unit (one_unit k (one_pow _)) j hy) i hx l

theorem start_energy (ha : Window u a) (i j k : Site) (r t x y z : ℝ) :
    action ha r t k (oneAt k z) (threeAt i j k x y 1) 0 =
      integrated u ha.pos r t i j k 1 x y z := by
  rw [action,orbit_zero]
  rfl

theorem end_energy (ha : Window u a) (hik : i ≠ k) (hjk : j ≠ k) (r t x y z : ℝ) :
    action ha r t k (oneAt k z) (threeAt i j k x y 1) Real.pi =
      integrated u ha.pos r t i j k (-1) x y (-z) := by
  simp only [action,half_turn ha.pos hik hjk,integrated]

theorem flipped (G : ℝ → ℝ → ℝ → ℝ) :
    cube (fun x y z => G x y (-z)) = -cube G := by
  simp only [cube,neg_neg,neg_sub]

theorem separate (hs : Signed u a i j k σ) (hk : κ ≠ 0)
    (h : r < t) (hc : ∀ v ∈ Icc r t, |v-s| ≤ a) :
    ¬ ∃ z : ℂ, ∀ x, (continuum b ρ hs.window).U κ r t x = z • x := by
  rintro ⟨l,hl⟩
  let G := integrated u hs.window.pos r t i j k
  have he : cube (G 1) = cube (fun x y z => G (-1) x y (-z)) := by
    refine cube_ext fun x y z hx hy hz => ?_
    have e := action_constant b ρ hs.window h.le hc k (oneAt k z)
      (threeAt i j k x y 1) (one_unit k hz) (three_unit i j k hx hy) hk hl Real.pi
    rw [start_energy,end_energy hs.window hs.ik hs.jk] at e
    exact e.symm
  rw [flipped] at he
  have hp : 0 < σ * cube (G 1) := endpoint_signed hs h hc (by simp)
  have hn : 0 < σ * cube (G (-1)) := endpoint_signed hs h hc (by simp)
  rw [he,mul_neg] at hp
  exact (not_lt_of_ge hn.le) (neg_pos.mp hp)

theorem no_return (hs : Signed u a i j k σ) (hk : κ ≠ 0) :
    TorusTomography.NoReturn (continuum b ρ hs.window) κ (Icc (s-a) (s+a)) := by
  intro r hr t ht h
  apply separate b ρ hs hk h
  intro v hv
  exact abs_le.mpr ⟨by linarith [hr.1,hv.1],by linarith [ht.2,hv.2]⟩

#print axioms start_energy
#print axioms end_energy
#print axioms separate
#print axioms no_return

end ADM.Quantum.TorusAtlas.Clip.Boundary
