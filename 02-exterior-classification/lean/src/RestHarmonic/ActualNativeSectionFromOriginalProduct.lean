import integration_tod3.RestActualNativeSpatialSectionAtlasForm
import integration_tod3.RestActualOriginalDOCSectionRebase

/-! The native section is produced by the original smooth
stationary product, including when it has been rebased to the
actual harmonic time slice at the one cofinal end. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y}

def restMassActualNativeSectionFromOriginalProduct
    (s : ℝ×Y≃H.actualOutsideOpen)
    (smooth : ContMDiff (RModel.prod CutModel) STModel ∞ s)
    (chartInverse : ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞
      (A.chart p).symm (A.chart p).target) :
    RestActualNativeSection A H.outside := by
  let n := H.actualOutsideOpen
  let κ := fun y : Y=>((0:ℝ),y)
  have κC : ContMDiff CutModel (RModel.prod CutModel) ∞ κ := contMDiff_const.prodMk contMDiff_id
  let f : Y→M := fun y=>(s (κ y)).val
  have fC : ContMDiff CutModel STModel ∞ f :=
    (contMDiff_subtype_val (I:=STModel) (U:=n)).comp (smooth.comp κC)
  exact {
    lift := f
    image := fun y _=>(s (κ y)).property
    written := fun p=>
      (fC.contMDiffOn (s:=Set.univ)).comp (chartInverse p) (fun _ _=>mem_univ _) }

theorem rest_mass_native_original_product_section_lift
    (s : ℝ×Y≃H.actualOutsideOpen)
    (smooth : ContMDiff (RModel.prod CutModel) STModel ∞ s)
    (chartInverse : ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞
      (A.chart p).symm (A.chart p).target) (x : Y) :
    (restMassActualNativeSectionFromOriginalProduct s smooth chartInverse).lift x=(s (0,x)).val := rfl

#print axioms restMassActualNativeSectionFromOriginalProduct
#print axioms rest_mass_native_original_product_section_lift
end
end EMClassification.Tod3.RestHarmonic
