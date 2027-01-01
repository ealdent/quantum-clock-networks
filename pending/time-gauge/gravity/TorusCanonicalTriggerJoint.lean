import TorusCanonicalTriggerLaw
/-! # Joint branch-vector and probability bounds through both first-passage tests -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

theorem history (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (r t : Reading a)
    (hl : |l| ≤ C) (hv : |v| ≤ C) (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    ∑ o, ‖run R n q d y h β r t l v k g f o (R.live h β (g 0) x) -
      post R q d y h β r t l v k g f x o‖^2 ≤ (3 * budget R h k)^2 := by
  let A := block R n q d y h β r l k g (fun j => f j 0)
  let B (i : Report R h k) := block R n q d y h β t v k (f (mark i.1)) (fun _ => f k k)
  let i₁ := Successive.seat R h β (g 0)
  let mid (o : Reports R h k) := B o.1 o.2 (atPort R q d y h β r l k g (fun j => f j 0) x o.1)
  have ho (i) : Complete (B i) := block_complete ..
  have h₁ : ∑ o, ‖run R n q d y h β r t l v k g f o (R.live h β (g 0) x) -
      mid o‖^2 ≤ budget R h k ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      (block_close H hm (hr.1 hx) r hl k g (fun j => f j 0))
    change ∑ j : Report R h k, ‖B i j (A i (i₁ x)) - B i j (atPort R q d y h β r l k g (fun j => f j 0) x i)‖^2 ≤ _
    simp_rw [← map_sub]
    exact ((ho i).iso _).le
  have h₂ : ∑ o, ‖mid o - post R q d y h β r t l v k g f x o‖^2 ≤
      (2 * budget R h k)^2 := by
    rw [Fintype.sum_prod_type]
    have hk (i : Report R h k) :
        ∑ j : Report R h k, ‖mid (i,j) - post R q d y h β r t l v k g f x (i,j)‖^2 ≤
          mass R h r k g i.1 * budget R h k ^ 2 := by
      simp only [mid,atPort,post,map_smul,mul_smul,← smul_sub,norm_smul,mul_pow,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (block_close H hm (hr.2 x hx (g (mark i.1)) l hl i.2) t hv k (f (mark i.1)) (fun _ => f k k)) (mass_pos ..)
    refine (Finset.sum_le_sum fun i _ => hk i).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,Finset.sum_add_distrib,← Finset.sum_mul,mass_one]
    nlinarith [sq_nonneg (budget R h k)]
  have h0 := budget_nonneg R h k
  exact (triangle h0 (by positivity) h₁ h₂).trans_eq (by ring)

theorem joint (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (r t : Reading a)
    (hl : |l| ≤ C) (hv : |v| ≤ C) (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    ∑ o, |prob R n q d y h β r t l v k g f x o -
      forecast R q d y h r t l v k g f x o| ≤ 6 * budget R h k := by
  have hp := (run_complete R n q d y h β r t l v k g f).iso (R.live h β (g 0) x)
  rw [R.live_norm,hx₁,one_pow] at hp
  have ht : ∑ o, ‖post R q d y h β r t l v k g f x o‖^2 = 1 := by
    simp_rw [post_sq]
    rw [forecast_sum,hx₁,one_pow]
  have h₀ := budget_nonneg R h k
  have hu := Successive.variation hp ht (by positivity) (history H hr hm hx r t hl hv k g f)
  simp_rw [post_sq] at hu
  simp_rw [prob,born]
  exact hu.trans_eq (by ring)

#print axioms history
#print axioms joint

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
