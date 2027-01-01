import TorusCanonicalShearGateOffset

/-! # Exact arbitrary-graph free-time covariance, including the inverse flux test -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Regraph
open TorusSpace ADM.Slice.GraphFlux ADM.Slice.Tidal
open Quantum.LatticeTT (freq)
open Surface (Source Trial)

theorem test_later (T : R) (d : ℝ) (F : Data) :
    ADM.Slice.GraphFlux.test (later T d) F = ADM.Slice.GraphFlux.test T F := by
  apply LinearMap.ext
  intro D
  simp only [test_apply,flux,density_gate,gate_later]

theorem coeff_cos (T : R) (m : Label) (d : ℝ) (F : Data) :
    coefficient (later T d) (m,false) F =
      Real.cos (freq m.val.1*d) * coefficient T (m,false) F -
        Real.sin (freq m.val.1*d) * coefficient T (m,true) F := by
  have h := test_wave (later T d) F (m,false)
  rw [test_later,wave_cos,map_sub,map_smul,map_smul,test_wave,test_wave,smul_eq_mul,smul_eq_mul] at h
  linarith only [h]

theorem coeff_sin (T : R) (m : Label) (d : ℝ) (F : Data) :
    coefficient (later T d) (m,true) F =
      Real.sin (freq m.val.1*d) * coefficient T (m,false) F +
        Real.cos (freq m.val.1*d) * coefficient T (m,true) F := by
  have h := test_wave (later T d) F (m,true)
  rw [test_later,wave_sin,map_add,map_smul,map_smul,test_wave,test_wave,smul_eq_mul,smul_eq_mul] at h
  linarith only [h]

theorem shifted (T : R) (d : ℝ) (F : Data) :
    creator (later T d) F = Fock.shift d 0 (creator T F) := by
  funext k
  by_cases h : k.1 = 0
  · obtain ⟨k,i⟩ := k
    change k = 0 at h
    subst k
    rw [Fock.shift,creator_zero,creator_zero,mul_zero]
  let m : Label := ⟨k,h⟩
  change creator _ _ m.val = Fock.shift d 0 _ m.val
  rw [Fock.shift,creator_val,creator_val]
  have h0 : ADM.Slice.WaveSharp.angle m.val.1 0 = 0 := by simp [ADM.Slice.WaveSharp.angle]
  rw [h0,add_zero]
  change _ = Complex.exp ((↑(freq m.val.1*d):ℂ)*Complex.I) * _
  apply Complex.ext
  · rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    simp only [phasor,coeff_cos]
    ring
  · rw [Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    simp only [phasor,coeff_sin]
    ring

def slide (b : Source) (d : ℝ) : Source := ⟨later b.T d,space b.space d,b.F⟩

def move (b : Surface.Trial) (d : ℝ) : Surface.Trial :=
  { b with test := slide b.test d }

theorem detector (b : Surface.Trial) (d : ℝ) :
    (move b d).detector = slide b.detector d := by
  simp only [move,Surface.Trial.detector,slide,inverse_later b.test.space]

private theorem pulse_congr {f g : Fock.Mode → ℂ}
    {hf : Summable (fun k => ‖f k‖^2)} {h₀ : ∀ i, f (0,i) = 0}
    {hg : Summable (fun k => ‖g k‖^2)} {h₁ : ∀ i, g (0,i) = 0}
    (h : f = g) (l : ℝ) : Fock.Pulse.U f hf h₀ l = Fock.Pulse.U g hg h₁ l := by
  subst g; rfl

theorem slide_ideal (b : Source) (d l : ℝ) :
    (slide b d).ideal l = Fock.flow (-d) * b.ideal l * Fock.flow d := by
  change Fock.Pulse.U _ (slide b d).sum (slide b d).zero l =
    Fock.flow (-d) * Fock.Pulse.U _ b.sum b.zero l * Fock.flow d
  rw [Fock.Pulse.U_shift]
  exact pulse_congr (shifted b.T d b.F) l

#print axioms shifted
#print axioms detector
#print axioms slide_ideal
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
