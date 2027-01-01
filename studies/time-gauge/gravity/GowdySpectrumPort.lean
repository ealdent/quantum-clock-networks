import GowdySpectrumLimit

/-!
# Matrix elements of one- and two-quantum readouts

All vectors are built in the existing paired position representation.
The two-particle excitation has unit norm, accounting for the factor
`quad / 4` in its coherent overlap.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048



theorem fst_scale (a : ℝ) (z : Label) :
    fstZ (scale a z) = (a:ℂ) * fstZ z := by
  simp only [fstZ,scale,label,Complex.ofReal_mul]
  ring

theorem snd_scale (a : ℝ) (z : Label) :
    sndZ (scale a z) = (a:ℂ) * sndZ z := by
  simp only [sndZ,scale,label,Complex.ofReal_mul]
  ring

theorem quad_scale (a : ℝ) (z : Label) :
    quad (scale a z) = (a:ℂ)^2 * quad z := by
  rw [quad,quad,fst_scale,snd_scale,mul_pow,mul_pow,mul_add]

theorem overlap_scale (a : ℝ) (w z : Label) :
    overlap w (scale a z) = (a:ℂ) * overlap w z := by
  rw [overlap,overlap,fst_scale,snd_scale]
  ring

theorem quad_zero : quad origin = 0 := by simp [quad,origin,fstZ,sndZ,label]
theorem overlap_zero (w : Label) : overlap w origin = 0 := by
  simp [overlap,origin,fstZ,sndZ,label]

def alpha : H₂ := ket₂ Packet.ground.raise.read Weyl.vacuum
def beta : H₂ := ket₂ Weyl.vacuum Packet.ground.raise.read

theorem one_local (q p : ℝ) :
    ⟪Packet.ground.raise.read,W q p Weyl.vacuum⟫_ℂ =
    label q p * ⟪Weyl.vacuum,W q p Weyl.vacuum⟫_ℂ := by
  rw [←Packet.read_atom,←Packet.adjoint',Packet.eigen,inner_smul_right,Packet.ground_read]

theorem two_local (q p : ℝ) :
    ⟪Packet.two,W q p Weyl.vacuum⟫_ℂ =
    (label q p)^2 / 2 * ⟪Weyl.vacuum,W q p Weyl.vacuum⟫_ℂ := by
  rw [Packet.two,inner_smul_left,←Packet.read_atom,←Packet.adjoint',←Packet.adjoint',
    Packet.eigen₂,inner_smul_right,Packet.ground_read,map_div₀,map_one,map_ofNat]
  ring

theorem alpha_local (z : Label) :
    ⟪alpha,coherent z⟫_ℂ = fstZ z * ⟪vacuum₂,coherent z⟫_ℂ := by
  rw [alpha,coherent,vacuum₂,inner_ket₂,inner_ket₂,one_local,fstZ,mul_assoc]

theorem beta_local (z : Label) :
    ⟪beta,coherent z⟫_ℂ = sndZ z * ⟪vacuum₂,coherent z⟫_ℂ := by
  rw [beta,coherent,vacuum₂,inner_ket₂,inner_ket₂,one_local,sndZ]
  ring

theorem paired_local (z : Label) :
    ⟪pairedTwo,coherent z⟫_ℂ = quad z / 2 * ⟪vacuum₂,coherent z⟫_ℂ := by
  simp only [pairedTwo,inner_add_left,coherent,vacuum₂,inner_ket₂,two_local,quad,fstZ,sndZ]
  ring

theorem at_rest (i : ℕ) (z : Modes) (e : H₂) (v : ℂ)
    (h : ⟪e,coherent (z.val i)⟫_ℂ = v * ⟪vacuum₂,coherent (z.val i)⟫_ℂ) :
    ⟪slot (pack rest) i e,gen z⟫_ℂ = v * ⟪gen rest,gen z⟫_ℂ := by
  have he := inner_fill (pack rest) (pack z) i e ((pack z).val i)
  have hv := inner_fill (pack rest) (pack z) i ((pack rest).val i) ((pack z).val i)
  rw [fill_self] at he
  rw [fill_self,fill_self] at hv
  rw [gen,gen,slot_apply,he,hv]
  change _ * ⟪e,coherent (z.val i)⟫_ℂ =
    v * (_ * ⟪coherent origin,coherent (z.val i)⟫_ℂ)
  rw [h,coherent_origin]
  ring

theorem excitation_local (i : ℕ) (z : Modes) :
    ⟪excitation i,gen z⟫_ℂ = quad (z.val i) / 4 * ⟪gen rest,gen z⟫_ℂ := by
  rw [excitation,burst,inner_smul_left,at_rest i z pairedTwo _ (paired_local _),
    map_div₀,map_one,map_ofNat]
  ring

def first (n i : ℕ) := read n (slot (pack rest) i alpha)
def second (n i : ℕ) := read n (slot (pack rest) i beta)

theorem first_apply (n i : ℕ) (w : Modes) :
    first n i (gen w) = ((leak n i:ℂ) * fstZ (w.val i)) • D n (gen w) := by
  rw [first,read_gen,D_gen,env,at_rest i _ alpha _ (alpha_local _),smul_smul]
  simp only [damp,fst_scale]

theorem second_apply (n i : ℕ) (w : Modes) :
    second n i (gen w) = ((leak n i:ℂ) * sndZ (w.val i)) • D n (gen w) := by
  rw [second,read_gen,D_gen,env,at_rest i _ beta _ (beta_local _),smul_smul]
  simp only [damp,snd_scale]

def pairs (u : ℕ → ℂ) : Sector := ∑' i, u i • excitation i

theorem pairs_norm {u : ℕ → ℂ} (hu : Summable fun i => ‖u i‖^2) :
    ‖pairs u‖^2 = ∑' i, ‖u i‖^2 := by
  have h : HasSum (fun i => u i • excitation i) (pairs u) := (burst_sum rest hu).hasSum
  refine tendsto_nhds_unique (h.tendsto_sum_nat.norm.pow 2) ?_
  exact hu.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun N =>
    (excitation_orthonormal.orthogonalFamily.norm_sum u (Finset.range N)).symm)

theorem pairs_local {u : ℕ → ℂ} (hu : Summable fun i => ‖u i‖^2)
    (z : Modes) {N : ℕ} (hz : ∀ i ≥ N, z.val i = origin) :
    ⟪pairs u,gen z⟫_ℂ = (∑ i ∈ Finset.range N, conj (u i) * (quad (z.val i) / 4)) *
      ⟪gen rest,gen z⟫_ℂ := by
  have h : HasSum (fun i => u i • excitation i) (pairs u) := (burst_sum rest hu).hasSum
  have e := h.tendsto_sum_nat.inner (𝕜 := ℂ) (tendsto_const_nhds (x := gen z))
  have hs : HasSum (fun i => conj (u i) * (quad (z.val i) / 4))
      (∑ i ∈ Finset.range N, conj (u i) * (quad (z.val i) / 4)) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [Finset.mem_range,not_lt] at hi
    rw [hz i hi,quad_zero,zero_div,mul_zero]
  refine tendsto_nhds_unique e ?_
  refine (hs.tendsto_sum_nat.mul_const ⟪gen rest,gen z⟫_ℂ).congr' ?_
  filter_upwards with n
  simp only [Finset.sum_mul,sum_inner,inner_smul_left,excitation_local,mul_assoc]

#print axioms first_apply
#print axioms second_apply
#print axioms pairs_norm
#print axioms pairs_local
end ADM.Gowdy.Operator.Spectrum.Regular
