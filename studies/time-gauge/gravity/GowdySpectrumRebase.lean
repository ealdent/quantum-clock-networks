import GowdySpectrumSigned

/-!
# Independence of the spectral values from the preparation area

The transfer to another preparation area has determinant one. The
integrated quadratic energy transforms by congruence, so the frequencies
and the fixed subtraction prescription give identical spectral readings.
The measuring vectors and their probability laws can still depend on
the preparation.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Rebase

def pull (M : Step) (F : Form) : Form where
  xx := F.eval M.a M.c
  sym := F.xx*M.a*M.b + F.sym*(M.a*M.d + M.b*M.c) + F.pp*M.c*M.d
  pp := F.eval M.b M.d

theorem pull_eval (M : Step) (F : Form) (Q P : ℝ) :
    (pull M F).eval Q P = F.eval (M.top Q P) (M.bot Q P) := by
  simp only [pull,Form.eval,Step.top,Step.bot]
  ring

theorem pull_det (M : Step) (F : Form) :
    (pull M F).det = M.det^2 * F.det := by
  simp only [pull,Form.eval,Form.det,Step.det]
  ring

theorem form_ext {F G : Form} (h : ∀ x y, F.eval x y = G.eval x y) : F = G := by
  have a := h 1 0
  have b := h 0 1
  have c := h 1 1
  cases F
  cases G
  simp only [Form.eval] at a b c
  congr 1 <;> linarith

variable {k s r a t : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t)

include hk hs hr ht in
theorem raw_pull : Renorm.raw k s t = pull (scaled k s r) (Renorm.raw k r t) := by
  apply form_ext
  intro Q P
  have he := scaled_action hk hr ht (launch k s Q P)
  obtain ⟨ha,hb⟩ := scaled_transfer hk hs hr Q P
  obtain ⟨hc,hd⟩ := scaled_transfer hk hs ht Q P
  rw [ha,hb,hc,hd] at he
  rw [pull_eval,raw_eval,raw_eval,he.1,he.2]

include hk hs hr ha ht in
theorem integrated_pull :
    integrated k s a t = pull (scaled k s r) (integrated k r a t) := by
  apply form_ext
  intro Q P
  rw [pull_eval,integrated_eval hk s ha ht,integrated_eval hk r ha ht]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [raw_pull hk hs hr ((lt_min ha ht).trans_le hu.1),pull_eval]

include hk hs hr ha ht in
theorem frequency_eq :
    frequency (integrated k s a t) = frequency (integrated k r a t) := by
  rw [Spectrum.frequency_eq,Spectrum.frequency_eq,integrated_pull hk hs hr ha ht,pull_det,
    scaled_det hk hs hr,one_pow,one_mul]

theorem values (z : Occupation.Balanced) :
    eigenvalue (accumulated hs ha ht) z = eigenvalue (accumulated hr ha ht) z := by
  unfold eigenvalue bottom excess offset
  simp only [accumulated,frequency_eq (freq_pos _) hs hr ha ht]

theorem readings (z : Occupation.Balanced) :
    reading hs ha ht z = reading hr ha ht z := by
  unfold reading
  split
  · exact values hs hr ha ht z
  split
  · exact congrArg Neg.neg (values hs hr ht ha z)
  rfl

theorem spectral_set (z : ℂ) :
    InResolvent (accumulated hs ha ht).metricMean z ↔
      InResolvent (accumulated hr ha ht).metricMean z := by
  rw [←not_iff_not,pure_point,pure_point,spectral_values,spectral_values]
  exact exists_congr fun i => by rw [readings hs hr ha ht i]

#print axioms integrated_pull
#print axioms frequency_eq
#print axioms readings
#print axioms spectral_set
end Rebase
end ADM.Gowdy.Operator.Spectrum
