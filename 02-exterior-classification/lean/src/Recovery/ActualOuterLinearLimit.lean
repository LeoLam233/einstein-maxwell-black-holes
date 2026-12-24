import integration_tod3.RecoveryActualRayImproperLimit
import integration_tod3.RecoveryActualOuterChordEstimate

/-! C30R L5287-5291. The one true radial limit and actual two-chord
angular comparison give one common limit throughout the same
Cartesian end, at the stated pointwise 3/2 decay. -/
namespace EMClassification.Tod3.Recovery
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_recovery_common_cartesian_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : SpaceModel→E) (R C : ℝ) (R0 : 0<R) (C0 : 0≤C)
    (H : ContDiffOn ℝ 1 A {z | R<‖z‖})
    (B : ∀ z,R<‖z‖→‖fderiv ℝ A z‖≤C*‖z‖^(-(5/2):ℝ)) :
    ∃ Ainf : E,
      Tendsto (fun s : ℝ=>A (s • endUnitAxis 0)) atTop (𝓝 Ainf) ∧
      ∀ z,4*R+1≤‖z‖→‖A z-Ainf‖≤
        (4*C*(4:ℝ)^(5/2:ℝ)+(2/3)*C)*‖z‖^(-(3/2):ℝ) := by
  let e := endUnitAxis (0:Ix3)
  let U : Set SpaceModel := {z | R<‖z‖}
  let r₀ := R+1
  have Uo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have AC : ContinuousOn (fderiv ℝ A) U := H.continuousOn_fderiv_of_isOpen Uo le_rfl
  have AD (z : SpaceModel) (hz : R<‖z‖) : DifferentiableAt ℝ A z :=
    ((H z hz).contDiffAt (Uo.mem_nhds hz)).differentiableAt one_ne_zero
  have eu : ‖e‖=1 := actual_recovery_end_axis_norm 0
  have r₀p : 0<r₀ := by linarith only [R0]
  have Lnorm (s : ℝ) (hs : r₀≤s) : ‖s • e‖=s := by
    rw [norm_smul,Real.norm_of_nonneg (r₀p.le.trans hs),eu,mul_one]
  have Lfar (s : ℝ) (hs : r₀≤s) : R<‖s • e‖ := by
    rw [Lnorm s hs]
    linarith only [hs,show r₀=R+1 from rfl]
  let f : ℝ→E := fun s=>A (s • e)
  let d : ℝ→E := fun s=>fderiv ℝ A (s • e) e
  have dc : ContinuousOn d (Ici r₀) := by
    have Lc : Continuous (fun s : ℝ=>s • e) := continuous_id.smul continuous_const
    have Hc := AC.comp Lc.continuousOn (fun s hs=>Lfar s hs)
    exact Hc.clm_apply continuousOn_const
  have df (s : ℝ) (hs : r₀≤s) : HasDerivAt f (d s) s := by
    have L : HasDerivAt (fun s : ℝ=>s • e) e s := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id s).smul_const e
    exact (AD _ (Lfar s hs)).hasFDerivAt.comp_hasDerivAt s L
  have dp (s : ℝ) (hs : r₀≤s) : ‖d s‖≤C*s^(-(5/2):ℝ) := by
    calc
      _≤‖fderiv ℝ A (s • e)‖*‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _≤_ := by rw [eu,mul_one]; exact (B _ (Lfar s hs)).trans_eq (by rw [Lnorm s hs])
  obtain ⟨Ainf,hLim,rad⟩ := actual_recovery_ray_limit_power f d (-(5/2)) C r₀
    (by norm_num) C0 r₀p dc df dp
  refine ⟨Ainf,hLim,?_⟩
  intro z hz
  let r := ‖z‖
  have rR : 4*R<r := lt_of_lt_of_le (lt_add_one _) hz
  have rp : 0<r := by linarith only [R0,rR]
  have ru : r₀≤r := by linarith only [R0,hz,show r₀=R+1 from rfl]
  let v := r⁻¹ • z
  have V : ‖v‖=1 := by
    change ‖r⁻¹ • z‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
    exact inv_mul_cancel₀ rp.ne'
  have ev : r • v=z := by
    change r • (r⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have arc := actual_recovery_outer_shell_five_halves A R0 rR C0 AD B v e V eu
  rw [ev] at arc
  have rr := rad r ru
  have E' : (-(5/2):ℝ)+1= -(3/2) := by norm_num
  rw [E'] at rr
  have RR : ‖A (r • e)-Ainf‖≤(2/3)*C*r^(-(3/2):ℝ) := by
    change ‖A (r • e)-Ainf‖≤_ at rr
    linarith only [rr,show C * (-r ^ (-(3 / 2):ℝ) / (-(3 / 2)))=(2/3)*C*r^(-(3/2):ℝ) by ring]
  calc
    _≤‖A z-A (r • e)‖+‖A (r • e)-Ainf‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤(4*C*(4:ℝ)^(5/2:ℝ))*r^(-(3/2):ℝ)+(2/3)*C*r^(-(3/2):ℝ) := add_le_add arc RR
    _=_ := by change _=(4*C*(4:ℝ)^(5/2:ℝ)+(2/3)*C)*r^(-(3/2):ℝ); ring

#print axioms actual_recovery_common_cartesian_limit
end
end EMClassification.Tod3.Recovery
