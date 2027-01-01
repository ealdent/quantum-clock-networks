import TorusBoundarySpeed
import TorusBoundarySpectrum

/-! # Binary time resolution of order ℏ at unrestricted preparation cost -/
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

open TorusRead (read)
open TorusTomography (Probe)
open AntiWick.Infinite (neutral)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def chance (ha : Window u a) (p x : ↥neutral) :=
  TorusRead.read (continuum b ρ ha) (rate b c) s p x

def speedLimit (ha : Window u a) : ℝ := 2 * |(-4:ℝ)/c| * (|ha.major|+1)

theorem speedLimit_pos (ha : Window u a) : 0 < speedLimit ha := by
  have h : c ≠ 0 := u.branch
  exact mul_pos (mul_pos zero_lt_two (abs_pos.mpr (div_ne_zero (by norm_num) h)))
    (by positivity)

theorem contrast (ha : Window u a) {r t : ℝ} (hr : r ≤ t)
    {p x : ↥neutral} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    b.hbar * |chance b ρ ha p x r - chance b ρ ha p x t| ≤ speedLimit ha * (t-r) := by
  have hM (v : ℝ) (_ : v ∈ Icc r t) :
      ‖(continuum b ρ ha).H v‖ ≤ |ha.major| + 1 :=
    (op_norm b ρ ha (time_mem ha.pos s v)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have he := single_read_bound (continuum b ρ ha) (rate b c) s hr hM hp hx
  refine (mul_le_mul_of_nonneg_left he b.hbar_pos.le).trans_eq ?_
  have hb := b.hbar_pos
  rw [rate,abs_div,abs_of_pos hb,speedLimit]
  field_simp

def Binary (ha : Window u a) (C : ℝ) : Prop :=
  let J := Icc (s-a) (s+a)
  (∀ r ∈ J, ∀ t ∈ J, C * b.hbar ≤ t-r → Full b ρ ha r t) ∧
  ∀ ε > 0, ∃ P : Finset (Probe particles), ∀ r ∈ J, ∀ t ∈ J, C*b.hbar ≤ t-r →
    ∃ w ∈ P, 1 - ε < chance b ρ ha w.p w.x r ∧ chance b ρ ha w.p w.x t < ε

theorem binary_scale (u : Atlas s c) :
    ∃ a > 0, ∃ ha : Window u a, ∃ C > 0, ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width),
      Binary b ρ ha C ∧ ∃ P : Finset (Probe particles), ∃ δ > 0, Resolution b ρ ha P δ := by
  obtain ⟨a,i,j,k,σ,hs⟩ := signed_exists u
  obtain ⟨C,hC,h⟩ := spectrum_window hs
  refine ⟨a,hs.window.pos,hs.window,C,hC,?_⟩
  intro b ρ
  refine ⟨⟨h b ρ,?_⟩,resolution b ρ hs⟩
  intro ε he
  exact finite_menu (continuum b ρ hs.window) (rate b c) s particles_dense isCompact_Icc
    (C*b.hbar) (fun r hr t ht hh => (h b ρ r hr t ht hh).1) he

#print axioms speedLimit_pos
#print axioms contrast
#print axioms binary_scale

end ADM.Quantum.TorusAtlas.Clip.Boundary
