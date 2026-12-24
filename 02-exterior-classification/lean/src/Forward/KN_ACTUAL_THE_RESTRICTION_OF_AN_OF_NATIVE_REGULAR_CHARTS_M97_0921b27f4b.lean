import integration_tod3.RestActualNativeSpatialSectionAtlas
import integration_tod3.RestActualPhysicalVectorDivergenceProduction
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryRicci ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
variable {M Y:Type*} [TopologicalSpace M] [TopologicalSpace Y] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M] {A:ActualSpatialMetricAtlas Y} {D:Set M}

def knActualNativeSectionOneForm (P:RestActualNativeSection A D) (b:(x:M)→TVec x→L[ℝ]ℝ)
    (p:Y) (y:SpaceModel) (i:Ix3):ℝ:=
  let s:=P.lift ∘ (A.chart p).symm
  b (s y) (mfderiv NativeSpaceModel STModel s y (endUnitAxis i))

omit [IsManifold STModel ∞ M] in
theorem kn_actual_the_pull_of_any_spacetime_covector_to_the_same_real_spatial_section_transforms_in_all_its_true_native_one_form_slots_by_the_same_original_chart_jacobian
    (P:RestActualNativeSection A D) (b:(x:M)→TVec x→L[ℝ]ℝ) (p q x:Y)
    (hx:x∈(A.chart p).source∩(A.chart q).source):
    let J:=actualSpatialJacobian (A.transition p q) (A.chart p x)
    knActualNativeSectionOneForm P b p (A.chart p x)=J.transpose *ᵥ knActualNativeSectionOneForm P b q (A.chart q x):=by
  intro J
  let y:=A.chart p x
  let z:=A.chart q x
  let s:=P.lift ∘ (A.chart p).symm
  let t:=P.lift ∘ (A.chart q).symm
  let T:=A.transition p q
  let L:=fderiv ℝ T y
  have zs:z∈(A.chart q).target:=(A.chart q).map_source hx.2
  have tc:=((P.written q z zs).contMDiffAt ((A.chart q).open_target.mem_nhds zs)).mdifferentiableAt (by simp)
  have tz:T y=z:=A.transition_reads hx.1
  have germ:s=ᶠ[𝓝 y] t∘T:=by
    filter_upwards [actual_spatialAtlas_local_written_overlap A p q x hx] with v hv
    change P.lift ((A.chart p).symm v)=P.lift ((A.chart q).symm ((A.chart q) ((A.chart p).symm v)))
    rw [(A.chart q).left_inv hv.2.2]
  have castRead(p₁ p₂:M) (h:p₁=p₂) (u:TVec p₁):
      b p₂ (tangentSpaceCast STModel p₁ p₂ u)=b p₁ u:=by
    subst p₂
    rfl
  have scalarRead(i:Ix3):b (s y) (mfderiv NativeSpaceModel STModel s y (endUnitAxis i))=
      b (t z) (mfderiv NativeSpaceModel STModel t z (L (endUnitAxis i))):=by
    calc
      _=b ((t∘T) y) (mfderiv NativeSpaceModel STModel (t∘T) y (endUnitAxis i)):=by
        rw [germ.mfderiv_eq (I:=NativeSpaceModel) (I':=STModel)]
        exact castRead ((t∘T) y) (s y) germ.self_of_nhds.symm _
      _=b (t (T y)) (mfderiv NativeSpaceModel STModel t (T y) (L (endUnitAxis i))):=by
        rw [mfderiv_comp y (show MDifferentiableAt NativeSpaceModel STModel t (T y) from tz.symm ▸ tc) (A.transitionDiff p q x hx).mdifferentiableAt,mfderiv_eq_fderiv]
        rfl
      _=_:=by rw [tz]
  have cj(i:Ix3):L (endUnitAxis i)=∑a:Ix3,J a i • endUnitAxis a:=by
    change L (endUnitAxis i)=∑a:Ix3,actualSpatialTransferMatrix L a i • endUnitAxis a
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (L (endUnitAxis i))).symm
  funext i
  change b (s y) (mfderiv NativeSpaceModel STModel s y (endUnitAxis i))=∑a:Ix3,J a i*b (t z) (mfderiv NativeSpaceModel STModel t z (endUnitAxis a))
  rw [scalarRead]
  let b₀:SpaceModel→L[ℝ]ℝ:=(b (t z)).comp (mfderiv NativeSpaceModel STModel t z)
  change b₀ (L (endUnitAxis i))=∑a:Ix3,J a i*b₀ (endUnitAxis a)
  rw [cj,map_sum]
  simp only [map_smul,smul_eq_mul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_pull_of_any_spacetime_covector_to_the_same_real_spatial_section_transforms_in_all_its_true_native_one_form_slots_by_the_same_original_chart_jacobian
