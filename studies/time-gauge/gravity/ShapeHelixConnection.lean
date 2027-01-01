import ShapeHelixResponse
import ADMLevi

/-! Linearize the actual Levi–Civita connection on the helical metric. -/
noncomputable section
namespace ADM.Quantum.ShapeTime.Helix
open TorusSpace Wheeler ADM.Chern
open ADM.Quantum.Chern.Family
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2048

variable {S : Type} [CommRing S] [Algebra ℝ S] {D : Chart S} (m : Metric D)

theorem derivative {T : Tensor S} (h : Sym T) (i j k : I) :
    m.change T i j k =
      (∑ l, (-T i l * (∑ b, m.q l b * m.G b j k) +
        m.b i l * firstKind D (both m.q T) l j k)) := by
  have he := congrArg Prod.snd (m.connection_derivative h i j k)
  simp only [Prod.snd_sum,jetMul,m.lower_first] at he
  exact he.symm

theorem connection (a x y s t p q r f : S)
    (hq : m.q = block a x y) (hb : m.b = block a (-x) (-y))
    (hg : m.G = coeff s t p q r) :
    ∃ u v w j k, m.change (long f) = rate s t f u v w j k := by
  refine ⟨half S * D.d 0 f,half S * D.d 1 f,half S * D.d 2 f,
    (a-x) * (-(half S) * D.d 1 f) + y * (half S * D.d 2 f),
    y * (half S * D.d 1 f) + (a+x) * (-(half S) * D.d 2 f),?_⟩
  funext i j k
  rw [derivative m (long_sym f),hq,hb,hg,lower_long]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals simp [rate,long,firstKind,coeff,block,Fin.sum_univ_three]
  all_goals ring

#print axioms derivative
#print axioms connection
end ADM.Quantum.ShapeTime.Helix
