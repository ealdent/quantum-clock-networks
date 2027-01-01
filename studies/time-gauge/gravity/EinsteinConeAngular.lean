import EinsteinConeLimits

/-! # The homogeneous Einstein kernel has its full angular limit

Each first spatial jet carries one rescaling. The tensor input itself is
unscaled, including the operation of projecting it onto the TT plane.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT EinsteinVertex Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1800000

variable {α : Type} {l : Filter α} {s : α → ℝ}
  {p q r : α → LatticeTT.Lattice} {u v w : LatticeTT.Lattice}
  {A B C : Tensor ℝ}
variable {U W : Connection ℝ} {f g h : α → Tensor ℝ}
  {H K : α → Connection ℝ}

private theorem t₂ (hf : Tendsto f l (𝓝 A)) (i j : I) :
    Tendsto (fun a => f a i j) l (𝓝 (A i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j

private theorem t₃ (hH : Tendsto H l (𝓝 U)) (i j k : I) :
    Tendsto (fun a => H a i j k) l (𝓝 (U i j k)) :=
  t₂ (tendsto_pi_nhds.mp hH i) j k

private theorem first_limit (hH : Tendsto H l (𝓝 U)) (d : ℝ) :
    Tendsto (fun a => first d (H a)) l (𝓝 (first d U)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mpr fun k => ?_
  exact (((t₃ hH j i k).add (t₃ hH k i j)).sub (t₃ hH i j k)).const_mul d

private theorem cross_limit (hf : Tendsto f l (𝓝 A)) (hH : Tendsto H l (𝓝 U)) (d : ℝ) :
    Tendsto (fun a => EinsteinVertex.cross d (f a) (H a)) l (𝓝 (EinsteinVertex.cross d A U)) := by
  have sq : Tendsto (fun a => squareJet d (f a) (H a)) l (𝓝 (squareJet d A U)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => ?_
    simp only [squareJet,Pi.smul_apply,Pi.add_apply,smul_eq_mul,act]
    exact ((tendsto_finset_sum _ fun e _ => (t₃ hH i j e).mul (t₂ hf e k)).add
      (tendsto_finset_sum _ fun e _ => (t₂ hf j e).mul (t₃ hH i e k))).const_mul d
  have rs : Tendsto (fun a => raised (f a) (first d (H a))) l (𝓝 (raised A (first d U))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => ?_
    exact tendsto_finset_sum _ (fun e _ => (t₂ hf i e).mul (t₃ (first_limit hH d) e j k))
  exact (first_limit sq d).sub rs

private theorem contract_limit (hf : Tendsto f l (𝓝 A)) (hH : Tendsto H l (𝓝 U))
    (hK : Tendsto K l (𝓝 W)) :
    Tendsto (fun a => EinsteinVertex.contract (f a) (H a) (K a)) l
      (𝓝 (EinsteinVertex.contract A U W)) := by
  simp only [contract_eq]
  refine tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun i _ =>
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun e _ => ?_
  exact (t₂ hf i j).mul (((t₃ hH k i e).mul (t₃ hK e k j)).sub
    ((t₃ hH e k e).mul (t₃ hK k i j)))

private theorem kernel_limit (hf : Tendsto f l (𝓝 A)) (hH : Tendsto H l (𝓝 U))
    (hK : Tendsto K l (𝓝 W)) (d : ℝ) :
    Tendsto (fun a => EinsteinVertex.kernel d (f a) (H a) (K a)) l (𝓝 (EinsteinVertex.kernel d A U W)) :=
  ((contract_limit hf.neg (first_limit hH d) (first_limit hK d)).add
    (contract_limit tendsto_const_nhds (cross_limit hf hH d) (first_limit hK d))).add
    (contract_limit tendsto_const_nhds (first_limit hH d) (cross_limit hf hK d))

private theorem plane_limit (hp : Direction l s p u) (hf : Tendsto f l (𝓝 A)) :
    Tendsto (fun a => s a • plane (p a) (f a)) l (𝓝 (plane u A)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mpr fun k => ?_
  simp only [Pi.smul_apply,smul_eq_mul,plane,← mul_assoc]
  exact (hp i).mul (t₂ hf j k)

private theorem factor_limit (hq : Direction l s q v) (hr : Direction l s r w)
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B)) (hh : Tendsto h l (𝓝 C)) :
    Tendsto (fun a => s a ^ 2 * factor (f a) (g a) (h a) (q a) (r a)) l
      (𝓝 (factor A B C v w)) := by
  refine (kernel_limit hf (plane_limit hq hg) (plane_limit hr hh) (1/2)).congr fun a => ?_
  rw [kernel_mul₂,kernel_mul₃,factor,pow_two,mul_assoc]

theorem angular_limit (hp : Direction l s p u) (hq : Direction l s q v) (hr : Direction l s r w)
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B)) (hh : Tendsto h l (𝓝 C)) :
    Tendsto (fun a => s a ^ 2 * angular (p a) (q a) (r a) (f a) (g a) (h a)) l
      (𝓝 (angular u v w A B C)) := by
  simp only [angular,mul_add]
  exact (((((factor_limit hq hr hf hg hh).add (factor_limit hr hq hf hh hg)).add
    (factor_limit hp hr hg hf hh)).add (factor_limit hr hp hg hh hf)).add
    (factor_limit hp hq hh hf hg)).add (factor_limit hq hp hh hg hf)

#print axioms angular_limit

end ADM.Quantum.HJ.TensorCubic.Shell
