import TOD2_REALIZATION_KN_ACTUAL_SQUARE_IS_PUBLISHED_MODEL_R3
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_METRIC_MATRIX_R3
import TOD2_REALIZATION_MP_ACTUAL_MAXWELL_DENSITY_R3

/-! When there is a single positive pole, the full shifted Cartesian
Reissner–Nordström metric, not just its radial or time coefficient,
is exactly the extreme conformastatic metric at every nonzero radius. -/
namespace EMClassification.MPCenters
open KNConverse Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def mpActualExtremeRN (P:MPCenters 1) : KNParameters :=
  ⟨P.mass 0,0,P.mass 0,0,P.mass_pos 0,le_rfl,by simp⟩

theorem mp_actual_single_pole_KN_is_extreme_has_its_own_mass_and_horizon (P:MPCenters 1) :
    P.mpActualExtremeRN.degenerate ∧ P.mpActualExtremeRN.outerRadius=P.mass 0 ∧
    P.mpActualExtremeRN.toPhysicalConverse.charge=P.mass 0 := by
  have m0:=P.mass_pos 0
  simp [KNParameters.degenerate,KNParameters.outerRadius,KNParameters.toPhysicalConverse,KNParameters.qsq,
    mpActualExtremeRN,Real.sqrt_sq m0.le]

theorem mp_actual_single_pole_full_KN_metric_is_identically_the_conformastatic_native_metric
    (P:MPCenters 1) (q:ℝ) (hq:0≤q) (n:Spatial) :
    knActualCompactMetricSlots P.mpActualExtremeRN.toPhysicalConverse q n =
      mpStaticNativeMetric (1+P.mass 0*q) := by
  let m:=P.mass 0
  let K:=P.mpActualExtremeRN.toPhysicalConverse
  have m0:0<m:=P.mass_pos 0
  have mk:K.M=m:=rfl
  have ak:K.spin=0:=rfl
  have ek:K.charge=m:=(P.mp_actual_single_pole_KN_is_extreme_has_its_own_mass_and_horizon).2.2
  have unit:1+m*q≠0:=by positivity
  have σ:knActualShiftedCompactSigma K q n=(1+m*q)^2:=by simp [knActualShiftedCompactSigma,mk,ak]
  have pot:knActualShiftedCompactPotential K q=2*m+m^2*q:=by rw [knActualShiftedCompactPotential,mk,ek];ring
  have mix (i:Ix3):knActualShiftedCompactMixedQuadratic K q n i=0:=by simp [knActualShiftedCompactMixedQuadratic,ak]
  have sp (i j:Ix3):knActualShiftedCompactSpatialLinear K q n i j=(2*m+m^2*q)*(if i=j then 1 else 0):=by
    simp [knActualShiftedCompactSpatialLinear,mk,ak,ek]
  change knActualCompactMetricSlots K q n=mpStaticNativeMetric (1+m*q)
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · change -1+q*(knActualShiftedCompactPotential K q/knActualShiftedCompactSigma K q n)=-(((1+m*q)^2)⁻¹)
      rw [pot,σ]
      field_simp [unit]
      ring
    · simp [knActualCompactMetricSlots,mpStaticNativeMetric,Matrix.diagonal,mix,Ne.symm (Fin.succ_ne_zero b)]
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [knActualCompactMetricSlots,mpStaticNativeMetric,Matrix.diagonal,mix]
    · by_cases h:a=b
      · subst b
        simp [knActualCompactMetricSlots,mpStaticNativeMetric,Matrix.diagonal,sp]
        ring
      · simp [knActualCompactMetricSlots,mpStaticNativeMetric,Matrix.diagonal,sp,h]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_single_pole_KN_is_extreme_has_its_own_mass_and_horizon
#print axioms EMClassification.MPCenters.mp_actual_single_pole_full_KN_metric_is_identically_the_conformastatic_native_metric
