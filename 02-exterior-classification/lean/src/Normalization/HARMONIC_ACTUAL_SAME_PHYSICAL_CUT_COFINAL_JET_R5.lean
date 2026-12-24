import TOD2_NORM_HARMONIC_ACTUAL_SAME_INVERSE_TWO_WEIGHTED_JETS_R4
import integration_tod3.RestActualTrueHarmonicSlice
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_RAW_SAME_FLOWBOX_R3

namespace EMClassification
open Set Filter Function Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_same_slice_spatial_projection (τ:ℝ) (x:SpaceModel) :
    normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ x)=x := by
  rw [←norm_original_tail_frame_symm_space_reads_native_projection]
  apply PiLp.ext
  intro i
  change restTimeWrittenSlice τ x i.succ=x i
  exact (rest_time_written_slice_reads τ x i).2

theorem norm_actual_same_harmonic_spatial_inverse_reads_C1_and_cofinality
    (J:SpaceTimeModel→SpaceTimeModel) (V:Set SpaceTimeModel) (o:IsOpen V)
    (S:ContDiffOn ℝ ∞ J V) (u:Ix4→SpaceModel→ℝ) (U0:∀i,u i 0=0)
    (I:∀z∈V,normActualRestWholeHarmonicCoordinates u (J z)=z)
    (F:∃R:ℝ,normActualRestPhysicalFarCoordinates R⊆V)
    (p:ℝ≥0) (G:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u)) (τ T:ℝ)
    (q:ℝ) (q1:q<1) (DJ:∀z∈V,‖fderiv ℝ J z‖≤(1-q)⁻¹) :
    let W:=fun x=>normOriginalRestDensitySpatialCL (J (restTimeWrittenSlice τ x))
    ∃R D:ℝ,1≤R ∧ 0≤D ∧
      ∀x:SpaceModel,R<‖x‖ → restTimeWrittenSlice τ x∈V ∧
        T<‖W x‖ ∧ ‖x‖≤(1+(p:ℝ))*‖W x‖ ∧
        DifferentiableAt ℝ W x ∧ ‖fderiv ℝ W x‖≤D := by
  intro W
  obtain ⟨R₀,Far⟩ := F
  let H:=normOriginalRestDensitySpatialCL
  let A:=restSpatialToSpaceTime
  let k:=1+(p:ℝ)
  have k0 : 0<k := by positivity
  have u₀ : 0≤(1-q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr q1.le)
  let R:=max (max R₀ 1) (k*T)
  let D:=‖H‖*((1-q)⁻¹*‖A‖)
  refine ⟨R,D,(le_max_right R₀ 1).trans (le_max_left _ _),by unfold D;positivity,?_⟩
  intro x X
  let z:=restTimeWrittenSlice τ x
  have hz : z∈V := by
    apply Far
    change R₀<‖H z‖
    rw [norm_actual_harmonic_same_slice_spatial_projection τ x]
    exact ((le_max_left R₀ 1).trans (le_max_left _ _)).trans_lt X
  have CQ := (norm_actual_harmonic_spatial_radius_comparison u U0 p G z (J z) (I z hz)).2.1
  change ‖H z‖≤k*‖W x‖ at CQ
  rw [norm_actual_harmonic_same_slice_spatial_projection τ x] at CQ
  have L : T<‖W x‖ := by
    by_contra! h
    exact (not_lt_of_ge (CQ.trans (mul_le_mul_of_nonneg_left h k0.le))) ((le_max_right _ _).trans_lt X)
  have Jd : DifferentiableAt ℝ J z := (S.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp)
  have d := H.hasFDerivAt.comp x (Jd.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt τ x))
  refine ⟨hz,L,CQ,d.differentiableAt,?_⟩
  have Fd : fderiv ℝ W x=H.comp ((fderiv ℝ J z).comp A) := d.fderiv
  rw [Fd]
  have Jb := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ J z) A).trans
    (mul_le_mul_of_nonneg_right (DJ z hz) (norm_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left Jb (norm_nonneg _))

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_same_slice_spatial_projection
#print axioms EMClassification.norm_actual_same_harmonic_spatial_inverse_reads_C1_and_cofinality

