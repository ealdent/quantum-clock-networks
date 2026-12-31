import TorusQuadraticLaunchCut
import TorusQuadraticLaunchSquare
import TorusQuadraticBridgeCut
import TorusShellCutoff

/-! A full, infinite-mode launch estimate for arbitrary finite-particle sectors. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open Real (exp)
open LatticeCharge (Site idx)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TensorForm (Index K K_pos K_ge_one)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff keep keep_apply)
open TorusAtlas.Clip (Window domain data rawQ rawP sqLength)
open AntiWick.Infinite (embed)
open AntiWick.Infinite.Packet (Labels)
open Noise (phasePoint)
variable {a s c L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}

open AntiWick.Infinite.Shell (cost mem_cutoff count_le)
open TorusQuantum (Mode)

/-- Count the shear and both traveling modes of each retained site. -/
theorem launch_dimension (hL : 1 ≤ L) :
    (Fintype.card (Mode (modes L)) : ℝ) + 1 ≤ 6918 * L^3 := by
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have hs : modes L ⊆ AntiWick.Infinite.Shell.cutoff (4*L) := by
    intro i hi
    have hk := (modes_iff i L).mp hi
    have hl : LatticeAtlas.length (idx i 0) ≤ 3*L := by
      calc
        _ ≤ ∑ _ : Fin 3, L := Finset.sum_le_sum fun j _ =>
          (LatticeAtlas.component_bound (idx i 0) j).trans hk
        _ = _ := by simp
    exact mem_cutoff.mpr (show LatticeAtlas.length (idx i 0) + siteFreq i ≤ 4*L
      by linarith only [hl,hk])
  have hc : ((modes L).card : ℝ) ≤ 16 * (6*L)^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ((AntiWick.Infinite.Shell.count_le
      (by positivity : 0 ≤ 4*L)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith : 2+4*L ≤ 6*L) 3) (by norm_num)))
  simp only [Mode,ScaleTT.Mode,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool,Nat.cast_add,Nat.cast_mul]
  norm_num
  linarith only [hc,one_le_pow₀ hL (n:=3)]

/-- The tail here is pointwise, before any integration. -/
theorem launch_pointwise (hm : Pair.Matched s β) (ρ : TorusQuantum.Width) (w : Window u a)
    (hL : 1 ≤ L) (hl : exp (-L) ≤ β.hbar) (z : Labels) :
    |(Noise.meter β ρ w 0).value z| ≤
      (launchPrice s ρ + tailBound s a) * β.hbar * L *
        (1 + launchRadius (embed (modes L)) z) := by
  have hx := Noise.point_mem β ρ w (by rw [abs_zero]; exact w.pos.le) z
  have ht := (cut_cost L hx (l:=1) zero_le_one le_rfl).2
  rw [quad_one,quad_one] at ht
  have hr : 0 ≤ launchRadius (embed (modes L)) z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu := launch_cut hm ρ w hL (S:=modes L) (fun i h => (modes_iff i _).mp h) z
  have hb := β.hbar_pos
  have hp := (launchPrice_pos s ρ).le
  have he := tailBound_nonneg s a
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  rw [Noise.meter_value,Noise.energy,abs_of_nonneg (vacuumEnergy_pos _)]
  have hy := (mul_le_mul_of_nonneg_left hl he).trans
    (le_mul_of_one_le_right (mul_nonneg he hb.le) hL)
  linarith only [ht,hu,hy,mul_nonneg (mul_nonneg hp hb.le) h₀,
    mul_nonneg (mul_nonneg (mul_nonneg he hb.le) h₀) hr]

/-- The total occupation contributes additively to the dimension term. Neither
the initial labels nor the Fock state require a momentum support restriction. -/
theorem launch_sharp (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L : ℝ, 1 ≤ L → exp (-L) ≤ β.hbar →
      ∀ (N : ℕ) (x : Fock AllMode), ‖x‖ ≤ 1 → ParticleCap x N →
      square (Noise.meter β ρ w 0) x ≤ (β.hbar * (C * L * (L^3 + (N:ℝ))))^2 := by
  let A := launchPrice s ρ + tailBound s a
  have hA : 0 < A := add_pos_of_pos_of_nonneg (launchPrice_pos _ _) (tailBound_nonneg _ _)
  refine ⟨2*A*6918,by positivity,?_⟩
  intro β hm L hL hl N x hx hc
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have hh := β.hbar_pos
  refine (launch_square hc hx (embed (modes L)) _ (launch_pointwise hm ρ w hL hl)).trans ?_
  change (2 * (A * β.hbar * L) * _)^2 ≤ _
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_mul_of_nonneg_left (show (Fintype.card (Mode (modes L)):ℝ) + N + 1 ≤
    6918 * (L^3 + N) by linarith only [launch_dimension hL,Nat.cast_nonneg (α:=ℝ) N])
      (by positivity : 0 ≤ 2 * (A * β.hbar * L))).trans_eq ?_
  ring

/-- Comparator interface with a single fourth power of the logarithmic scale. -/
theorem launch (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L : ℝ, 1 ≤ L → exp (-L) ≤ β.hbar →
      ∀ (N : ℕ) (x : Fock AllMode), ‖x‖ ≤ 1 → ParticleCap x N →
      square (Noise.meter β ρ w 0) x ≤ (β.hbar * (C * L^4 * ((N:ℝ)+1)))^2 := by
  obtain ⟨C,hC,h⟩ := launch_sharp w ρ
  refine ⟨C,hC,?_⟩
  intro β hm L hL hl N x hx hc
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have hh := β.hbar_pos
  refine (h β hm L hL hl N x hx hc).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  apply mul_le_mul_of_nonneg_left _ hh.le
  have hn : (N:ℝ) ≤ L^3 * N := le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hL)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn)
    (by positivity : 0 ≤ C * L)).trans_eq (by ring)

#print axioms launch_dimension
#print axioms launch_pointwise
#print axioms launch_sharp
#print axioms launch

end ADM.Quantum.Osgood.Quadratic
