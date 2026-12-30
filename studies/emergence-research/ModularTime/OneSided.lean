import Mathlib.MeasureTheory.Measure.CharacteristicFunction

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

open Set MeasureTheory Filter
open scoped ComplexConjugate
variable {f g : ℝ → ℂ}

/-- Fourier transform of a finite signed real measure carried on (0,∞).
The support may accumulate at the origin. -/
def Above (f : ℝ → ℂ) : Prop :=
  ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    μ (Iic 0) = 0 ∧ ν (Iic 0) = 0 ∧ ∀ t, f t = charFun μ t - charFun ν t

theorem char_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (μ+ν) t = charFun μ t + charFun ν t := by
  simp only [charFun_eq_integral_innerProbChar]
  exact integral_add_measure (BoundedContinuousFunction.integrable _ _)
    (BoundedContinuousFunction.integrable _ _)

theorem Above.neg (h : Above f) : Above (-f) := by
  obtain ⟨μ,ν,x,y,p,q,e⟩ := h
  exact ⟨ν,μ,y,x,q,p,fun t => by simp only [Pi.neg_apply,e,neg_sub]⟩

theorem Above.sub (h : Above f) (k : Above g) : Above (f-g) := by
  obtain ⟨μ,ν,x,y,p,q,e⟩ := h
  obtain ⟨α,β,u,v,r,s,d⟩ := k
  refine ⟨μ+β,ν+α,inferInstance,inferInstance,?_,?_,?_⟩
  · rw [Measure.add_apply,p,s,zero_add]
  · rw [Measure.add_apply,q,r,zero_add]
  intro t
  rw [Pi.sub_apply,e,d,char_add,char_add]
  ring

def flip (μ : Measure ℝ) := μ.map (fun x => (-1:ℝ)*x)

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (flip μ) :=
  by unfold flip; infer_instance

theorem flip_disjoint {μ : Measure ℝ} (p : μ (Iic 0) = 0) :
    flip μ (Ioi 0) = 0 := by
  rw [flip,Measure.map_apply (by fun_prop) measurableSet_Ioi]
  apply measure_mono_null _ p
  intro x h
  simp only [mem_preimage,mem_Ioi,neg_one_mul] at h
  exact le_of_lt (neg_pos.mp h)

theorem total_mass {μ : Measure ℝ} (p : μ (Iic 0) = 0) : μ (Ioi 0) = μ univ := by
  apply measure_congr
  have h : Ioi (0:ℝ) ∈ ae μ := by rwa [mem_ae_iff,compl_Ioi]
  filter_upwards [h] with x hx
  exact propext (iff_of_true hx (mem_univ x))

theorem Above.opposite (h : Above f) (k : Above g) (e : ∀ t, f t = g (-t)) :
    f 0 = 0 := by
  obtain ⟨μ,ν,x,y,p,q,c⟩ := h
  obtain ⟨α,β,u,v,r,s,d⟩ := k
  have z : μ + flip β = ν + flip α := by
    apply Measure.ext_of_charFun
    funext t
    rw [char_add,char_add,flip,flip,charFun_map_mul,charFun_map_mul,neg_one_mul]
    have a := e t
    rw [c,d] at a
    linear_combination a
  have a := congrArg (fun (m : Measure ℝ) => m (Ioi 0)) z
  dsimp only at a
  rw [Measure.add_apply,Measure.add_apply,flip_disjoint s,flip_disjoint r,
    add_zero,add_zero,total_mass p,total_mass q] at a
  rw [c,charFun_zero,charFun_zero,measureReal_def,measureReal_def,a,sub_self]
end ModularTime.Words
