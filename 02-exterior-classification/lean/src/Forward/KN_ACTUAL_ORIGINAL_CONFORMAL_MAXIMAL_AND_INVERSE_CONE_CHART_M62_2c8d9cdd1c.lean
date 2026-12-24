import integration_tod3.RecoveryActualRotatingScalarRegisteredAcrossOriginalPhysicalAtlas
import integration_tod3.RecoveryActualRotationFlatKillingGerm
import integration_tod3.RecoveryActualConformalKillingCovector
import INPUT_FOUNDATION
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 PairedGeometry SpinClifford SpatialChartCovariance
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

def knActualNativeMapOneform (P:SpaceModel→M) (η:(z:M)→TVec z→L[ℝ]ℝ) (y:SpaceModel):Tangent:=
  fun i=>η (P y) (mfderiv CutModel STModel P y (endUnitAxis i))

def knActualDevelopedOriginalSpatialShift (Q:SpaceModel→M) (G:MetricField M) (T:(z:M)→TVec z)
    (u:SpaceModel→ℝ) (y:SpaceModel):SpaceModel:=
  WithLp.toLp 2 (Real.exp (2*u y) • knActualNativeMapOneform Q (fun z=>G z (T z)) y)

theorem kn_actual_the_spacetime_mixed_form_computed_on_the_developed_original_graph_is_the_true_pullback_of_the_native_mixed_form_under_its_genuine_inverse_spatial_chart
    (P Q:SpaceModel→M) (η:(y:M)→TVec y→L[ℝ]ℝ) (f:SpaceModel→SpaceModel) (z:SpaceModel)
    (pd:MDifferentiableAt CutModel STModel P (f z)) (fd:DifferentiableAt ℝ f z)
    (germ:Q=ᶠ[𝓝 z](P∘f)):
    knActualNativeMapOneform Q η z=(actualChartJacobian f z).transpose *ᵥ knActualNativeMapOneform P η (f z):=by
  have fm:MDifferentiableAt CutModel CutModel f z:=mdifferentiableAt_iff_differentiableAt.mpr fd
  have value:Q z=P (f z):=germ.self_of_nhds
  have D:=germ.mfderiv_eq (I:=CutModel) (I':=STModel)
  rw [mfderiv_comp z pd fm,mfderiv_eq_fderiv] at D
  let L:SpaceModel→L[ℝ]ℝ:=(η (P (f z))).comp (mfderiv CutModel STModel P (f z))
  have lu (v:SpaceModel):L v=∑b:Ix3,v b*L (endUnitAxis b):=by
    calc
      L v=L (∑b:Ix3,v b • endUnitAxis b):=congrArg (fun y:SpaceModel=>L y) (sum_smul_endUnitAxis v).symm
      _=∑b:Ix3,L (v b • endUnitAxis b):=map_sum L _ _
      _=_:=by simp only [map_smul,smul_eq_mul]
  funext i
  change η (Q z) (mfderiv CutModel STModel Q z (endUnitAxis i))=
    ∑b:Ix3,actualChartJacobian f z b i*η (P (f z)) (mfderiv CutModel STModel P (f z) (endUnitAxis b))
  have vel:mfderiv CutModel STModel Q z (endUnitAxis i)=mfderiv CutModel STModel P (f z) (fderiv ℝ f z (endUnitAxis i)):=congrArg (fun U:SpaceModel→L[ℝ]SpaceTimeModel=>U (endUnitAxis i)) D
  rw [vel,value]
  change L (fderiv ℝ f z (endUnitAxis i))=_
  rw [lu]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_axis_jacobian f z fd j i]
  rfl

theorem kn_actual_a_developed_original_cylindrical_section_measures_its_Euclidean_shift_from_the_one_original_metric_time_row_without_a_field_identification
    (P Q:SpaceModel→M) (G:MetricField M) (T:(x:M)→TVec x)
    (f:SpaceModel→SpaceModel) (u v:SpaceModel→ℝ) (z:SpaceModel)
    (pd:MDifferentiableAt CutModel STModel P (f z)) (fd:DifferentiableAt ℝ f z)
    (germ:Q=ᶠ[𝓝 z](P∘f)) (scale:v z=u (f z)):
    (knActualDevelopedOriginalSpatialShift Q G T v z).ofLp=
      actualRecoveryCovectorPull f (actualRecoveryConformalCovector u (knActualNativeMapOneform P (fun y=>G y (T y)))) z:=by
  have e:=kn_actual_the_spacetime_mixed_form_computed_on_the_developed_original_graph_is_the_true_pullback_of_the_native_mixed_form_under_its_genuine_inverse_spatial_chart P Q (fun y=>G y (T y)) f z pd fd germ
  change Real.exp (2*v z) • knActualNativeMapOneform Q (fun y=>G y (T y)) z=
    (actualChartJacobian f z).transpose *ᵥ (Real.exp (2*u (f z)) • knActualNativeMapOneform P (fun y=>G y (T y)) (f z))
  rw [scale,e,Matrix.mulVec_smul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_developed_original_cylindrical_section_measures_its_Euclidean_shift_from_the_one_original_metric_time_row_without_a_field_identification
