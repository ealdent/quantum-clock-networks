import LatticeChartLinear

/-! # Multiplication in the real Wiener algebra with no loss of radius -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Term.plus (a b : (Term E)) : (Term E) :=
  ⟨a.n+b.n,a.p+b.p,a.r+b.r+Real.pi/2,-(a.c*b.c)/2⟩
def Term.minus (a b : (Term E)) : (Term E) :=
  ⟨a.n-b.n,a.p-b.p,a.r-b.r+Real.pi/2,(a.c*b.c)/2⟩

theorem Term.joint_le (a b z : (Term E)) (h : |z.c| = |a.c| * |b.c| / 2)
    (hn : ‖z.n‖ ≤ ‖a.n‖ + ‖b.n‖)
    (hp : ∀ i, |(z.p i:ℝ)| ≤ |(a.p i:ℝ)| + |(b.p i:ℝ)|) :
    z.mass ≤ (a.mass * b.mass)/2 := by
  have hs : z.size ≤ a.size + b.size := by
    simp only [size,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hp i)
  calc
    _ ≤ |z.c| * Real.exp ((‖a.n‖ + a.size) + (‖b.n‖ + b.size)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
    _ = _ := by rw [h,Real.exp_add,mass,mass]; ring

theorem Term.plus_mass (a b : (Term E)) : (a.plus b).mass ≤ a.mass * b.mass / 2 := by
  apply a.joint_le b
  · simp [plus,abs_div,abs_mul]
  · exact norm_add_le a.n b.n
  · intro i
    simpa only [plus,Pi.add_apply,Int.cast_add] using abs_add_le (a.p i:ℝ) (b.p i:ℝ)

theorem Term.minus_mass (a b : (Term E)) : (a.minus b).mass ≤ a.mass * b.mass / 2 := by
  apply a.joint_le b
  · simp [minus,abs_div,abs_mul]
  · exact norm_sub_le a.n b.n
  · intro i
    simpa only [minus,Pi.sub_apply,Int.cast_sub] using abs_sub (a.p i:ℝ) (b.p i:ℝ)

theorem Term.product (a b : (Term E)) (s : E) (x : Point) :
    eval x ((a.minus b).value s) + eval x ((a.plus b).value s) =
      eval x (a.value s) * eval x (b.value s) := by
  have hd : phase (a.p-b.p) x = phase a.p x - phase b.p x := by
    simp [phase,sub_mul,Finset.sum_sub_distrib]
  have hp : phase (a.p+b.p) x = phase a.p x + phase b.p x := by
    simp [phase,add_mul,Finset.sum_add_distrib]
  let A := phase a.p x + (a.n s+a.r)
  let B := phase b.p x + (b.n s+b.r)
  simp only [value,minus,plus,map_smul,smul_eq_mul,sine_eval,hd,hp,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  rw [show phase a.p x - phase b.p x + ((a.n s - b.n s) + (a.r-b.r+Real.pi/2)) =
      A-B+Real.pi/2 by dsimp [A,B]; ring,
      show phase a.p x + phase b.p x + ((a.n s + b.n s) + (a.r+b.r+Real.pi/2)) =
      A+B+Real.pi/2 by dsimp [A,B]; ring,Real.sin_add_pi_div_two,Real.sin_add_pi_div_two,
      Real.cos_sub,Real.cos_add A B]
  dsimp only [A,B]
  ring

theorem Cost.mul {f g : (Family E)} {r u : ℝ} (hf : Cost f r) (hg : Cost g u) :
    Cost (f*g) (r*u) := by
  have hr := hf.nonneg
  obtain ⟨ι,a,hf,ha,ra⟩ := hf
  obtain ⟨κ,b,hg,hb,rb⟩ := hg
  let v := fun i : ι × κ => (a i.1).mass * (b i.2).mass
  have hv : Summable v := ha.mul_of_nonneg hb (fun i => (a i).nonneg) (fun i => (b i).nonneg)
  have hsum : (∑' i, v i) ≤ r*u := by
    rw [(ha.hasSum.mul hb.hasSum hv).tsum_eq]
    exact mul_le_mul ra rb (tsum_nonneg fun i => (b i).nonneg) hr
  have hl (d : ι × κ → (Term E)) (hd : ∀ i, (d i).mass ≤ v i / 2) :
      ∃ F, Series F d ∧ Cost F (r*u/2) := by
    have hs := Summable.of_nonneg_of_le (fun i => (d i).nonneg) hd (hv.div_const 2)
    obtain ⟨F,hF⟩ := realize d hs
    refine ⟨F,hF,ι × κ,d,hF,hs,(hs.tsum_le_tsum hd (hv.div_const 2)).trans ?_⟩
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right hsum (by norm_num)
  obtain ⟨F,hF,h₁⟩ := hl (fun i => (a i.1).minus (b i.2)) (fun _ => Term.minus_mass _ _)
  obtain ⟨G,hG,h₂⟩ := hl (fun i => (a i.1).plus (b i.2)) (fun _ => Term.plus_mass _ _)
  have eq : f*g = F+G := by
    funext s
    apply eval_ext
    intro x
    rw [Pi.mul_apply,Pi.add_apply,map_mul,map_add]
    have hm := (hF s x).add (hG s x)
    simp only [Term.product] at hm
    exact ((hf s x).mul (hg s x) hm.summable).unique hm
  rw [eq]
  simpa only [add_halves] using h₁.add h₂

#print axioms Cost.mul
end ADM.Quantum.LatticeChart
