import TOD2_REALIZATION_KN_ACTUAL_FULL_SPHERE_CONNECTED_R4
import TOD2_REALIZATION_KN_ACTUAL_SPHERE_SMOOTH_FROM_THREE_PHYSICAL_ROWS_R4
import MODEL_FOUNDATION_R3

/-! The six native sphere charts and the canonical public round sphere
give the same actual smooth angular manifold and the same measured
ambient Cartesian inclusion. The proof includes the rotation axes. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

local notation "SkyModel" => modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))

theorem kn_actual_native_to_published_sky_same_smooth_both_ways :
    let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
    ContMDiff KNActualSphereModel SkyModel ∞ knActualNativeSphereHomeomorph ∧
      ContMDiff SkyModel KNActualSphereModel ∞ knActualNativeSphereHomeomorph.symm := by
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
  let _ : IsManifold KNActualSphereModel ∞ KNUnitDirection:=knOriginalUnitSphereIsManifold
  let _ : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨by simp⟩
  let A:=knActualNativeSphereHomeomorph
  constructor
  · let f:=fun n:KNUnitDirection=>WithLp.toLp 2 n.val
    have F : ContMDiff KNActualSphereModel CutModel ∞ f:=
      (WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        (contMDiff_pi_space.mpr kn_actual_whole_sphere_original_native_components_are_smooth)
    exact F.codRestrict_sphere (fun n=>(A n).property)
  · apply kn_actual_sphere_smooth_from_same_three_cartesian_rows SkyModel A.symm A.symm.continuous
    have F : ContMDiff SkyModel CutModel ∞ (Subtype.val:KNsky→SpaceModel):=
      contMDiff_coe_sphere
    intro i
    let L:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact L.contDiff.contMDiff.comp F

theorem kn_actual_native_published_angular_same_cartesian_inclusion_slope
    (x:KNUnitDirection) :
    let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
    ∀u:TangentSpace KNActualSphereModel x,
      let y:=knActualNativeSphereHomeomorph x
      let v:=mfderiv KNActualSphereModel SkyModel knActualNativeSphereHomeomorph x u
      (mfderiv SkyModel CutModel (Subtype.val:KNsky→SpaceModel) y v:SpaceModel)=
        mfderiv KNActualSphereModel CutModel
          (fun n:KNUnitDirection=>WithLp.toLp 2 n.val) x u := by
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
  let _ : IsManifold KNActualSphereModel ∞ KNUnitDirection:=knOriginalUnitSphereIsManifold
  let _ : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨by simp⟩
  change ∀u:TangentSpace KNActualSphereModel x,_
  intro u y v
  have F : ContMDiff SkyModel CutModel ∞ (Subtype.val:KNsky→SpaceModel):=contMDiff_coe_sphere
  have A := kn_actual_native_to_published_sky_same_smooth_both_ways.1
  exact (mfderiv_comp_apply x (F.contMDiffAt.mdifferentiableAt (by simp))
    (A.contMDiffAt.mdifferentiableAt (by simp)) u).symm

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_to_published_sky_same_smooth_both_ways
#print axioms EMClassification.KNConverse.kn_actual_native_published_angular_same_cartesian_inclusion_slope
