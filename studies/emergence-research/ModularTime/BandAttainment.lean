import ModularTime.BandTest
noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest

namespace Band

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The sign agrees with the rotating frame in Device. -/
def GroundBand (A : Device E) :=
  ∃ H : E →L[ℂ] E, (∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ) ∧
    (∀ v, 0 ≤ (⟪v,H v⟫_ℂ).re) ∧ (∀ v, ‖H v‖ ≤ ‖v‖) ∧ H A.g = 0 ∧
    (∀ v, H v = 0 → ∃ c : ℂ, v = c • A.g) ∧
    (∀ t v, HasDerivAt (fun s => A.U s v) (Complex.I • H (A.U t v)) t)

/-- Construct a simple-ground realization for every centered probability budget
with no residual mass at zero, including singular laws. -/
theorem realize (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℝ) (h : 0 < p)
    (b : InBand μ) (d : ∀ᵐ x ∂μ, x ≠ 0) (m : μ.real univ = p*(1-p)) :
    ∃ A : Device (Space (extend μ p)), GroundBand A ∧ A.Spectral μ ∧ A.p = p ∧
      ∀ t, A.diff t = payoff μ t := by
  have k := extend_band b p
  exact ⟨clock b d m h,⟨energy k,energy_sym k,energy_pos k,energy_le k,rest k p,
    simple k h,equation k⟩,observed b d m h,first b d m h,change (observed b d m h)⟩

/-- The lower bound is realized by a concrete unitary group, a single
projector and a simple ground, at every allowed delay simultaneously. -/
theorem attained (a : ℝ) (ha : 0 < a) (hs : a ≤ 1/4) :
    ∃ u z : SeqR, Balanced a u z ∧
      IsGreatest {r : ℝ | ∃ ν, Allowed ν ∧ ∀ t, a ≤ t → r ≤ payoff ν t} (guaranteed a u) ∧
      ∃ A : Device (Space (extend (trial a u) (1/2))), GroundBand A ∧
        A.Spectral (trial a u) ∧ A.p = 1/2 ∧ IsLeast (A.diff '' Ici a) (guaranteed a u) := by
  have p : Small a := ⟨ha,hs⟩
  obtain ⟨u,z,h⟩ := p.balance
  haveI := trial_finite a h.radius.sum
  have r := trial_support a u
  have d : ∀ᵐ x ∂trial a u, x ≠ 0 :=
    r.mono fun _ t => ne_of_gt (lt_of_lt_of_le (by norm_num) t.1)
  obtain ⟨A,y,k,f,_⟩ := realize (trial a u) (1/2) (by norm_num) r.band d
    (by rw [trial_mass p h.radius]; norm_num)
  have l := h.clock p r.band k
  have q := l.2.mpr ⟨f,rfl⟩
  obtain ⟨t,x,c⟩ := l.1
  refine ⟨u,z,h,h.value p,A,y,k,f,⟨t,x,c.antisymm (q t x)⟩,?_⟩
  rintro _ ⟨s,e,rfl⟩
  exact q s e

end Band
end ModularTime.Alarm

