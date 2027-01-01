import TorusCanonicalBeamEnergyCount

/-! # First and second moments of additive observables on the beam -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Filter
open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (GroupLaw)
open ADM.Slice.WaveSharp (Momentum)
open ADM.Slice.Tidal (Slot)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Smear (Profile)
open ADM.Slice.Tidal.Scalar (omega)
open Fock (incl embed ground total flow code)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000
variable {δ : ℝ} {p : Profile δ} {b : Slot} (S : Scan p b)

/-- It suffices to give the increments on the two active modes. -/
theorem Scan.beam_moments (R : ℝ) (f : Fock.Occ → ℝ) (u v : ℝ) (hz : f 0 = 0)
    (h₁ : ∀ μ, f (Fock.code S.first.mode ::ₘ μ) = u + f μ)
    (h₂ : ∀ μ, f (Fock.code S.second.mode ::ₘ μ) = v + f μ) :
    HasSum (fun μ => f μ * ‖incl (S.beam R) μ‖^2) (R^2*(u+v)/9) ∧
    HasSum (fun μ => f μ^2 * ‖incl (S.beam R) μ‖^2)
      ((R^2*(u+v)/9)^2 + R^2*(u^2+v^2)/9) := by
  let k := Fock.code S.first.mode
  let l := Fock.code S.second.mode
  have hne : k ≠ l := Fock.code.injective.ne S.distinct
  have ht (μ : Fock.Occ) (hs : ∀ i ∈ μ, i = k ∨ i = l) :
      f μ = u*(μ.count k:ℝ) + v*(μ.count l:ℝ) := by
    induction μ using Multiset.induction_on with
    | empty => simp [hz]
    | cons i μ ih =>
      have hi := ih (fun j hj => hs j (Multiset.mem_cons_of_mem hj))
      rcases hs i (Multiset.mem_cons_self i μ) with rfl|rfl
      · rw [h₁,hi,Multiset.count_cons_self,Multiset.count_cons_of_ne hne.symm]
        push_cast
        ring
      · rw [h₂,hi,Multiset.count_cons_self,Multiset.count_cons_of_ne hne]
        push_cast
        ring
  have hweight (g : Fock.Occ → ℝ) (x y : ℝ)
      (hx : HasSum (fun μ => g (k ::ₘ μ) * ‖incl (S.beam R) μ‖^2) x)
      (hy : HasSum (fun μ => g (l ::ₘ μ) * ‖incl (S.beam R) μ‖^2) y) :
      HasSum (fun μ => g μ * f μ * ‖incl (S.beam R) μ‖^2)
        (u*(R^2/9*x) + v*(R^2/9*y)) := by
    have ha := S.beam_shift R (k:=k) (.inl rfl) (f:=g) hx
    have hb := S.beam_shift R (k:=l) (.inr rfl) (f:=g) hy
    refine ((ha.mul_left u).add (hb.mul_left v)).congr_fun fun μ => ?_
    by_cases h : incl (S.beam R) μ = 0
    · rw [h]
      simp
    rw [ht μ (S.beam_supported R h)]
    ring
  have hfirst : HasSum (fun μ => f μ * ‖incl (S.beam R) μ‖^2) (R^2*(u+v)/9) := by
    have h := hweight (fun _ => 1) 1 1 (by simpa using S.beam_mass R) (by simpa using S.beam_mass R)
    rw [show u*(R^2/9*1) + v*(R^2/9*1) = R^2*(u+v)/9 by ring] at h
    simpa only [one_mul] using h
  refine ⟨hfirst,?_⟩
  have hi (i : Momentum) (α : ℝ) (hi : ∀ μ, f (i ::ₘ μ) = α + f μ) :
      HasSum (fun μ => f (i ::ₘ μ) * ‖incl (S.beam R) μ‖^2) (α + R^2*(u+v)/9) := by
    have h := ((S.beam_mass R).mul_left α).add hfirst
    rw [mul_one] at h
    exact h.congr_fun fun μ => by rw [hi,add_mul]
  have h := hweight f _ _ (hi k u h₁) (hi l v h₂)
  rw [show u*(R^2/9*(u+R^2*(u+v)/9))+v*(R^2/9*(v+R^2*(u+v)/9)) =
    (R^2*(u+v)/9)^2+R^2*(u^2+v^2)/9 by ring] at h
  exact h.congr_fun fun μ => by rw [sq]

theorem Scan.beam_particles (R : ℝ) :
    HasSum (fun μ : Fock.Occ => (μ.card:ℝ) * ‖incl (S.beam R) μ‖^2) (2*R^2/9) ∧
    HasSum (fun μ : Fock.Occ => (μ.card:ℝ)^2 * ‖incl (S.beam R) μ‖^2)
      ((2*R^2/9)^2 + 2*R^2/9) := by
  have h := S.beam_moments R (fun μ => (μ.card:ℝ)) 1 1 (by simp)
    (fun μ => by simp [add_comm]) (fun μ => by simp [add_comm])
  rw [show R^2*((1:ℝ)+1)/9 = 2*R^2/9 by ring,show R^2*((1:ℝ)^2+1^2)/9 = 2*R^2/9 by ring] at h
  exact h

theorem Scan.beam_energy_sums (R : ℝ) :
    HasSum (fun μ => Fock.total μ * ‖incl (S.beam R) μ‖^2) (R^2*(1+√2)/9) ∧
    HasSum (fun μ => Fock.total μ^2 * ‖incl (S.beam R) μ‖^2)
      ((R^2*(1+√2)/9)^2 + R^2/3) := by
  have h := S.beam_moments R Fock.total 1 (√2) (by simp [Fock.total])
    (fun μ => by simp [S.first.freq]) (fun μ => by simp [S.second.freq])
  rw [show R^2*(1^2+(√2)^2)/9 = R^2/3 by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring] at h
  exact h

#print axioms Scan.beam_moments
#print axioms Scan.beam_particles
#print axioms Scan.beam_energy_sums
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
