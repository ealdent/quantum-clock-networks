import SliceWeylWitness

/-! # Two nonzero frequencies of every localized tidal component -/
noncomputable section
namespace ADM.Slice.Tidal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega)
open Projector
open Smear (Profile)
open Slot
variable {δ t : ℝ} {p : Profile δ} {k : Momentum} {b : Slot}

/-- A wavelength oblique to all three coordinate axes. -/
def slant : Momentum := fun i => if i = 2 then 0 else 1

theorem slant_freq : omega slant = Real.sqrt 2 := by
  norm_num [omega,slant,show (0 : I) ≠ 2 by decide,show (1 : I) ≠ 2 by decide,Fin.sum_univ_succ]

theorem slant_area (p : Profile δ) : area p slant = p.a 1 ^ 2 := by
  norm_num [area,slant,show (0 : I) ≠ 2 by decide,show (1 : I) ≠ 2 by decide,Fin.prod_univ_succ,p.zero,pow_two]

theorem slant_diag (i : I) : 0 < P (wave slant) i i := by
  have hq : Projector.sq (wave slant) = 2 := by
    norm_num [Projector.sq,wave,slant,show (0 : I) ≠ 2 by decide,show (1 : I) ≠ 2 by decide,Fin.sum_univ_succ]
  rw [P,hq]
  by_cases h : i = 2 <;> norm_num [wave,slant,h,ADM.delta]

theorem slant_pair (p : Profile δ) (b : Slot) : 0 < pair p b b slant := by
  have hw : 0 < weight p slant := by
    rw [weight,slant_area,slant_freq]
    have h := p.one
    positivity
  have e (i j : I) : 0 < pair p (E i j) (E i j) slant := by
    rw [pair_EE,diagonal]
    exact mul_pos hw (div_pos (mul_pos (slant_diag i) (slant_diag j)) two_pos)
  cases b with
  | E i j => exact e i j
  | B i j => rw [pair_BB]; exact e i j

theorem signal_of_pair (he : 0 < pair (p.combine p) b b k) :
    ∃ d, signal p k d b ≠ 0 := by
  by_contra! h
  rw [pair] at he
  simp only [← signal_mul _ (combine_area p p),h,zero_mul,Finset.sum_const_zero] at he
  exact lt_irrefl _ he

/-- Every admissible profile and every electric or magnetic component
contains two rationally independent frequencies. -/
theorem two_lines (p : Profile δ) (b : Slot) :
    ∃ m l : Fock.Mode, omega m.1 = 1 ∧ omega l.1 = Real.sqrt 2 ∧
      signal p m.1 m.2 b ≠ 0 ∧ signal p l.1 l.2 b ≠ 0 := by
  obtain ⟨k,hk,hp⟩ := witness (p.combine p) b
  obtain ⟨d,hd⟩ := signal_of_pair (show 0 < pair (p.combine p) b b k by
    rw [hp]; exact div_pos (p.combine p).one two_pos)
  obtain ⟨e,he⟩ := signal_of_pair (slant_pair (p.combine p) b)
  exact ⟨(k,d),(slant,e),hk,slant_freq,hd,he⟩

#print axioms slant_freq
#print axioms slant_area
#print axioms slant_diag
#print axioms slant_pair
#print axioms signal_of_pair
#print axioms two_lines

end ADM.Slice.Tidal
