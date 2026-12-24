import integration_tod3.StationaryActualSpatialReflection
import integration_tod3.RestActualNativeProductCoordinates
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic ChartCovariance StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def knActualSpatialDomainSignFlipLinear:SpaceModel≃ₗ[ℝ]SpaceModel where
  toFun y:=WithLp.toLp 2 (fun i=>spatialAxisSign i.succ*y i)
  invFun y:=WithLp.toLp 2 (fun i=>spatialAxisSign i.succ*y i)
  left_inv y:=by ext i;change spatialAxisSign i.succ*(spatialAxisSign i.succ*y i)=y i;unfold spatialAxisSign;split <;> ring
  right_inv y:=by ext i;change spatialAxisSign i.succ*(spatialAxisSign i.succ*y i)=y i;unfold spatialAxisSign;split <;> ring
  map_add' u v:=by ext i;change spatialAxisSign i.succ*(u i+v i)=spatialAxisSign i.succ*u i+spatialAxisSign i.succ*v i;ring
  map_smul' t u:=by ext i;change spatialAxisSign i.succ*(t*u i)=t*(spatialAxisSign i.succ*u i);ring

def knActualSpatialDomainSignFlip:SpaceModel≃L[ℝ]SpaceModel:=knActualSpatialDomainSignFlipLinear.toContinuousLinearEquiv

def knActualReflectedPhysicalOrbitChart {Y:Type*} [TopologicalSpace Y] (e:OpenPartialHomeomorph Y SpaceModel):OpenPartialHomeomorph Y SpaceModel:=
  e.trans knActualSpatialDomainSignFlip.toHomeomorph.toOpenPartialHomeomorph

theorem kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product
    {Y M S:Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S)) (W:ℝ×Y≃H.actualOutsideOpen) (e:OpenPartialHomeomorph Y SpaceModel) (c:ℝ)
    (ec:ContMDiffOn CutModel NativeSpaceModel ∞ e e.source) (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target):
    let a:=knActualReflectedPhysicalOrbitChart e
    a.source=e.source ∧ (∀q,a q=knActualSpatialDomainSignFlip (e q)) ∧
    ContMDiffOn CutModel NativeSpaceModel ∞ a a.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target ∧
    (∀z,restMassActualProductChartRead W a c z=restMassActualProductChartRead W e c (spatialAxisReflection z)) ∧
    (∀q,spatialAxisReflection (actualAxisRepack.symm (0,a q))=actualAxisRepack.symm (0,e q)):=by
  intro a
  let R:=knActualSpatialDomainSignFlip
  have invol (v:SpaceModel):R.symm v=R v:=rfl
  have source:a.source=e.source:=by ext q;change (q∈e.source ∧ e q∈(univ:Set SpaceModel))↔q∈e.source;simp
  have forward(q:Y):a q=R (e q):=rfl
  have inv(v:SpaceModel):a.symm v=e.symm (R.symm v):=rfl
  have ic:ContMDiff NativeSpaceModel NativeSpaceModel ∞ R:=contMDiff_iff_contDiff.mpr R.contDiff
  have ii:ContMDiff NativeSpaceModel NativeSpaceModel ∞ R.symm:=contMDiff_iff_contDiff.mpr R.symm.contDiff
  have comes(v:SpaceModel) (hv:v∈a.target):R.symm v∈e.target:=hv.2
  have axes(z:SpaceTimeModel):restActualGraphProjection (spatialAxisReflection z)=R (restActualGraphProjection z):=by
    apply PiLp.ext;intro i;rfl
  refine ⟨source,forward,?_,?_,?_,?_⟩
  · rw [source];exact ic.comp_contMDiffOn ec
  · exact ei.comp ii.contMDiffOn (fun v hv=>comes v hv)
  · intro z
    change W (c*z 0,a.symm (restActualGraphProjection z))=W (c*(spatialAxisReflection z) 0,e.symm (restActualGraphProjection (spatialAxisReflection z)))
    rw [inv,invol,axes,show (spatialAxisReflection z) 0=z 0 by exact actual_spatialAxisReflection_time z]
  · intro q
    apply actualAxisRepack.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change axisRead 0 (spatialAxisReflection (actualAxisRepack.symm (0,a q)))=0
      rw [actual_spatialAxisReflection_time,←actual_axisRepack_time,ContinuousLinearEquiv.apply_symm_apply]
    · change restActualGraphProjection (spatialAxisReflection (actualAxisRepack.symm (0,a q)))=e q
      rw [axes,show restActualGraphProjection (actualAxisRepack.symm (0,a q))=a q from congrArg Prod.snd (actualAxisRepack.apply_symm_apply (0,a q)),forward,←invol,R.symm_apply_apply]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product
