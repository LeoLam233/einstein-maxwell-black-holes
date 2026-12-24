import integration_tod3.RecoveryActualRayImproperLimit
import integration_tod3.SpinActualSpatialVolumeOverlap

/-! The actual Cartesian development with common derivative to
order r^-3/2 has uniformly bounded affine error. The constant is
fixed on one genuine compact physical sphere. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_recovery_written_affine_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Y : SpaceModel→E) (Ainf : SpaceModel→L[ℝ]E) (R C : ℝ) (hR : 0<R) (hC : 0≤C)
    (H : ContDiffOn ℝ 1 Y {z | R<‖z‖})
    (bound : ∀ z,R<‖z‖→‖fderiv ℝ Y z-Ainf‖≤C*‖z‖^(-(3/2):ℝ)) :
    ∃ M≥0,∀ z,R+1≤‖z‖→‖Y z-Ainf z‖≤M := by
  let r₀ := R+1
  let U : Set SpaceModel := {z | R<‖z‖}
  let G := fun x=>Y x-Ainf x
  have Uo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have r0 : 0<r₀ := by linarith only [hR]
  have Ssub : Metric.sphere (0:SpaceModel) r₀⊆U := by
    intro z hz
    have N : ‖z‖=r₀ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    change R<‖z‖
    rw [N]
    linarith only [show r₀=R+1 from rfl]
  have Gc : ContinuousOn G U := H.continuousOn.sub Ainf.continuous.continuousOn
  obtain ⟨K,Kb⟩ := (isCompact_sphere (0:SpaceModel) r₀).exists_bound_of_continuousOn (Gc.mono Ssub)
  let M := max K 0+4*C*r₀^(-(1/2):ℝ)
  have M0 : 0≤M := add_nonneg (le_max_right _ _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg r0.le _))
  refine ⟨M,M0,?_⟩
  intro z hz
  let r := ‖z‖
  have zR : r₀≤r := hz
  have rp : 0<r := r0.trans_le zR
  let v := r⁻¹ • z
  have v1 : ‖v‖=1 := by
    change ‖r⁻¹ • z‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
    exact inv_mul_cancel₀ rp.ne'
  have zv : r • v=z := by
    change r • (r⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have Ln (s : ℝ) (hs : r₀≤s) : ‖s • v‖=s := by
    rw [norm_smul,Real.norm_of_nonneg (r0.le.trans hs),v1,mul_one]
  have far (s : ℝ) (hs : r₀≤s) : R<‖s • v‖ := by
    rw [Ln s hs]
    linarith only [hs,show r₀=R+1 from rfl]
  let f : ℝ→E := fun s=>G (s • v)
  let d : ℝ→E := fun s=>(fderiv ℝ Y (s • v)-Ainf) v
  have DC : ContinuousOn (fun y=>fderiv ℝ Y y-Ainf) U :=
    (H.continuousOn_fderiv_of_isOpen Uo le_rfl).sub continuousOn_const
  have dc : ContinuousOn d (Ici r₀) := by
    have LC : Continuous (fun s : ℝ=>s • v) := continuous_id.smul continuous_const
    exact (DC.comp LC.continuousOn (fun s hs=>far s hs)).clm_apply continuousOn_const
  have DD (s : ℝ) (hs : r₀≤s) : HasDerivAt f (d s) s := by
    have L : HasDerivAt (fun s : ℝ=>s • v) v s := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id s).smul_const v
    have hd : s • v∈U := far s hs
    have hY := ((H _ hd).contDiffAt (Uo.mem_nhds hd)).differentiableAt one_ne_zero
    exact (hY.hasFDerivAt.sub Ainf.hasFDerivAt).comp_hasDerivAt s L
  have DB (s : ℝ) (hs : r₀≤s) : ‖d s‖≤C*s^(-(3/2):ℝ) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [v1,mul_one]
    exact (bound _ (far s hs)).trans_eq (by rw [Ln s hs])
  obtain ⟨L,_,n⟩ := actual_recovery_ray_limit_power f d (-(3/2)) C r₀
    (by norm_num) hC r0 dc DD DB
  have err (s : ℝ) (hs : r₀≤s) : ‖f s-L‖≤2*C*r₀^(-(1/2):ℝ) := by
    have er := n s hs
    rw [show (-(3/2):ℝ)+1= -(1/2) by norm_num] at er
    have hp : s^(-(1/2):ℝ)≤r₀^(-(1/2):ℝ) :=
      Real.rpow_le_rpow_of_nonpos r0 hs (by norm_num)
    have prod := mul_le_mul_of_nonneg_left hp hC
    linarith only [er,prod,show C*(-s^(-(1/2):ℝ)/(-(1/2)))=2*(C*s^(-(1/2):ℝ)) by ring]
  have bK : ‖f r₀‖≤K := by
    change ‖G (r₀ • v)‖≤K
    apply Kb
    rw [Metric.mem_sphere,dist_zero_right]
    exact Ln r₀ le_rfl
  change ‖G z‖≤M
  rw [←zv]
  change ‖f r‖≤M
  calc
    _≤‖f r-f r₀‖+‖f r₀‖ := by
      have H := norm_add_le (f r-f r₀) (f r₀)
      rwa [sub_add_cancel] at H
    _≤(‖f r-L‖+‖L-f r₀‖)+‖f r₀‖ :=
      add_le_add (norm_sub_le_norm_sub_add_norm_sub (f r) L (f r₀)) le_rfl
    _≤(2*C*r₀^(-(1/2):ℝ)+2*C*r₀^(-(1/2):ℝ))+max K 0 := by
      rw [norm_sub_rev L]
      exact add_le_add (add_le_add (err r zR) (err r₀ le_rfl)) (bK.trans (le_max_left _ _))
    _=_ := by unfold M; ring

#print axioms actual_recovery_written_affine_error
end
end EMClassification.Tod3.Recovery
