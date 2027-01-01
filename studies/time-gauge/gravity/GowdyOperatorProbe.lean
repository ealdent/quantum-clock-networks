import GowdyOperatorTail

/-!
# Centered coherent probes with a nonzero two-quanta overlap
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Product
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

def displaced : Label := ⟨1,0,0,0⟩

def centered : H₂ := coherent displaced - ⟪vacuum₂,coherent displaced⟫_ℂ • vacuum₂

theorem centered_orthogonal : ⟪vacuum₂,centered⟫_ℂ = 0 := by
  have h : ⟪vacuum₂,vacuum₂⟫_ℂ = 1 := vacuum_inner Position₂.h
  rw [centered,inner_sub_right,inner_smul_right,h,mul_one,sub_self]

theorem center_signal : ⟪(1/2:ℂ) • pairedTwo,centered⟫_ℂ =
    (Real.exp (-(1:ℝ)/4):ℂ) / 4 := by
  have hv : ⟪Weyl.vacuum,Weyl.vacuum⟫_ℂ = 1 := Packet.ground_read ▸ Packet.ground_norm
  have he : ⟪pairedTwo,vacuum₂⟫_ℂ = 0 := by
    rw [←inner_conj_symm,pairedTwo_orthogonal,map_zero]
  have ht : ⟪Packet.two,Weyl.vacuum⟫_ℂ = 0 := by
    rw [←inner_conj_symm,Packet.two_orthogonal,map_zero]
  rw [inner_smul_left,centered,inner_sub_right,inner_smul_right,he,mul_zero,sub_zero,
    pairedTwo,inner_add_left,coherent,displaced]
  simp only [W_zero,inner_ket₂,hv,ht,mul_zero,add_zero,mul_one]
  rw [Packet.two,inner_smul_left,←Packet.read_atom,←Packet.adjoint',←Packet.adjoint',
    Packet.eigen₂,inner_smul_right,Packet.ground_read,Packet.read_atom,vacuum_coefficient]
  simp only [map_div₀,map_one,map_ofNat,label,Complex.ofReal_one,Complex.ofReal_zero,
    zero_mul,add_zero,one_pow,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  ring

theorem centered_nonzero : centered ≠ 0 := by
  intro h
  have e := center_signal
  rw [h,inner_zero_right] at e
  exact (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (by norm_num : (4:ℂ) ≠ 0)) e.symm

def probe : H₂ := (‖centered‖:ℂ)⁻¹ • centered

theorem probe_unit : ‖probe‖ = 1 := by
  rw [probe,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr centered_nonzero)]

theorem probe_orthogonal : ⟪vacuum₂,probe⟫_ℂ = 0 := by
  rw [probe,inner_smul_right,centered_orthogonal,mul_zero]

def signal : ℂ := ⟪swapPair probe,vacuum₂⟫_ℂ

theorem signal_ne : signal ≠ 0 := by
  have h : swapPair (swapPair probe) = probe := Submodule.reflection_reflection _ probe
  have e := swapPair.inner_map_map (swapPair probe) vacuum₂
  rw [h,swapPair_vacuum] at e
  rw [signal,←e,←inner_conj_symm,probe,inner_smul_right,center_signal]
  exact (map_ne_zero _).mpr (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr centered_nonzero))) (div_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (by norm_num)))

def probeAt (w : Modes) (i : ℕ) := slot (pack w) i probe

theorem odd_slot (w : Modes) (i : ℕ) {u : H₂} (h : ⟪vacuum₂,u⟫_ℂ = 0) :
    reflectAt i (slot (pack w) i u) = -slot (pack w) i u := by
  rw [reflectAt,site_slot,mirror_apply _ vacuum₂_norm,h,mul_zero,zero_smul,zero_sub,map_neg]

theorem slot_project (w : Modes) (i : ℕ) (hi : w.val i = origin)
    (u : H₂) {x : Sector} (hx : reflectAt i x = x) :
    ⟪slot (pack w) i u,x⟫_ℂ = ⟪u,vacuum₂⟫_ℂ * ⟪gen w,x⟫_ℂ := by
  have h : ⟪vacuum₂,u - ⟪vacuum₂,u⟫_ℂ • vacuum₂⟫_ℂ = 0 := by
    have e : ⟪vacuum₂,vacuum₂⟫_ℂ = 1 := vacuum_inner Position₂.h
    rw [inner_sub_right,inner_smul_right,e,mul_one,sub_self]
  have e : slot (pack w) i vacuum₂ = gen w := by
    have m := slot_self (pack w) i
    rw [vacant w i hi] at m
    exact m
  have r := odd_even (odd_slot w i h) hx
  rw [map_sub,map_smul,e,inner_sub_left,inner_smul_left,inner_conj_symm] at r
  exact sub_eq_zero.mp r

theorem probe_overlap (w : Modes) (i : ℕ) (hi : w.val i = origin)
    {x : Sector} (hx : reflectAt i x = x) :
    ⟪probeAt w i,flipAt i x⟫_ℂ = signal * ⟪gen w,x⟫_ℂ := by
  have e := (flipAt i).inner_map_map (slot (pack w) i (swapPair probe)) x
  have h : swapPair (swapPair probe) = probe := Submodule.reflection_reflection _ probe
  rw [flipAt,site_slot,h,slot_project w i hi _ hx] at e
  exact e

theorem probe_orthonormal (w : Modes) (N : ℕ) (hN : ∀ i ≥ N, w.val i = origin) :
    Orthonormal ℂ (fun j => probeAt w (j+N)) := by
  constructor
  · intro j
    have h := fill_self (pack w) (j+N)
    rw [vacant w _ (hN _ (Nat.le_add_left N j))] at h
    have hg : ‖gen w‖ = 1 := by
      have h' := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gen w)
      rw [gen_inner,RCLike.one_re] at h'
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h')
    dsimp only
    rw [probeAt,slot_apply,norm_fill,h,probe_unit,mul_one]
    exact hg
  · intro i j hij
    exact odd_even (odd_slot w _ probe_orthogonal)
      (reflect_other w _ _ (hN _ (Nat.le_add_left N i)) (by omega) _)

def replace (w : Modes) (i : ℕ) : Modes :=
  ⟨fun j => if j = i then displaced else w.val j,by
    obtain ⟨N,hN⟩ := w.property
    refine ⟨max N (i+1),fun j hj => ?_⟩
    dsimp only
    rw [if_neg (by omega : j ≠ i),hN j (by omega)]⟩

theorem project_probe (w : Modes) (i : ℕ) (hi : w.val i = origin) : avgMap (probeAt w i) ∈ test := by
  have h : slot (pack w) i (coherent displaced) = gen (replace w i) := by
    rw [slot_apply,gen]
    apply congrArg ket
    apply Subtype.ext
    funext j
    by_cases e : j = i <;> simp [pack,fill,replace,e]
  have e : slot (pack w) i vacuum₂ = gen w := by
    have m := slot_self (pack w) i
    rw [vacant w i hi] at m
    exact m
  simp only [probeAt,probe,centered,map_smul,map_sub,h,e]
  exact test.smul_mem _ (test.sub_mem (packet _).property (test.smul_mem _ (packet _).property))

theorem project_odd (w : Modes) (i : ℕ) :
    reflectAt i (avgMap (probeAt w i)).val = -(avgMap (probeAt w i)).val := by
  change reflectAt i (average (slot (pack w) i probe)) = -average (slot (pack w) i probe)
  rw [commute_average _ (fun θ => rotate_reflect θ i),odd_slot _ _ probe_orthogonal,average_neg]

#print axioms center_signal
#print axioms centered_nonzero
#print axioms probe_unit
#print axioms probe_orthogonal
#print axioms signal_ne
#print axioms slot_project
#print axioms probe_overlap
#print axioms probe_orthonormal
#print axioms project_probe
#print axioms project_odd
end ADM.Gowdy.Operator
