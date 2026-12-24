import TOD2_REALIZATION_KN_ACTUAL_WRITTEN_SIGNED_FULL_SMOOTH_R2
import Mathlib.Geometry.Manifold.Instances.Real

/-! Product manifold structures for the literal original carrier
and every original signed radial collar. These are not new points. -/
namespace EMClassification.KNConverse
open Set TopologicalSpace
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false

@[instance_reducible] def knActualCarrierCharts (U:Opens ℝ) :
    ChartedSpace KNFourProductModel (ℝ×U×KNUnitDirection) :=
  letI : ChartedSpace ℝ U := TopologicalSpace.Opens.instChartedSpace U
  letI : ChartedSpace (ℝ×ℝ) KNUnitDirection := knOriginalUnitSphereChartedSpace
  letI : ChartedSpace (ModelProd ℝ (ℝ×ℝ)) (U×KNUnitDirection) :=
    prodChartedSpace ℝ U (ℝ×ℝ) KNUnitDirection
  prodChartedSpace ℝ ℝ (ModelProd ℝ (ℝ×ℝ)) (U×KNUnitDirection)

theorem kn_actual_original_carrier_smooth (U:Opens ℝ) :
    letI : ChartedSpace KNFourProductModel (ℝ×U×KNUnitDirection) := knActualCarrierCharts U
    IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (ℝ×U×KNUnitDirection) := by
  let _ : ChartedSpace ℝ U := TopologicalSpace.Opens.instChartedSpace U
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection := knOriginalUnitSphereChartedSpace
  let _ : IsManifold KNActualSphereModel ∞ KNUnitDirection := knOriginalUnitSphereIsManifold
  let _ : IsManifold (modelWithCornersSelf ℝ ℝ) ∞ U := inferInstance
  let _ : ChartedSpace (ModelProd ℝ (ℝ×ℝ)) (U×KNUnitDirection) :=
    prodChartedSpace ℝ U (ℝ×ℝ) KNUnitDirection
  let _ : IsManifold ((modelWithCornersSelf ℝ ℝ).prod KNActualSphereModel) ∞ (U×KNUnitDirection) :=
    IsManifold.prod U KNUnitDirection
  let _ : ChartedSpace KNFourProductModel (ℝ×U×KNUnitDirection) := knActualCarrierCharts U
  change IsManifold (modelWithCornersSelf ℝ (ℝ×(ℝ×(ℝ×ℝ)))) ∞ (ℝ×U×KNUnitDirection)
  rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod (𝕜:=ℝ) (E:=ℝ) (F:=ℝ×ℝ)]
  exact IsManifold.prod (H:=ℝ) (H':=ModelProd ℝ (ℝ×ℝ))
    (I:=modelWithCornersSelf ℝ ℝ) (I':=(modelWithCornersSelf ℝ ℝ).prod KNActualSphereModel)
    ℝ (U×KNUnitDirection)

def knExteriorOpenRadial (P:Parameters) : Opens ℝ := ⟨Ioi (outer P),isOpen_Ioi⟩
def knSignedOpenRadial (lo hi:ℝ) : Opens ℝ := ⟨Ioo lo hi,isOpen_Ioo⟩

abbrev knActualExteriorProductCharts (P:Parameters) : ChartedSpace KNFourProductModel (KNExteriorCarrier P) :=
  knActualCarrierCharts (knExteriorOpenRadial P)

abbrev knActualSignedProductCharts (lo hi:ℝ) : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi) :=
  knActualCarrierCharts (knSignedOpenRadial lo hi)

theorem kn_actual_exterior_carrier_manifold (P:Parameters) :
    letI : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNExteriorCarrier P) :=
  kn_actual_original_carrier_smooth (knExteriorOpenRadial P)

theorem kn_actual_signed_carrier_manifold (lo hi:ℝ) :
    letI : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi) := knActualSignedProductCharts lo hi
    IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNSignedCollarCarrier lo hi) :=
  kn_actual_original_carrier_smooth (knSignedOpenRadial lo hi)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_exterior_carrier_manifold
#print axioms EMClassification.KNConverse.kn_actual_signed_carrier_manifold
