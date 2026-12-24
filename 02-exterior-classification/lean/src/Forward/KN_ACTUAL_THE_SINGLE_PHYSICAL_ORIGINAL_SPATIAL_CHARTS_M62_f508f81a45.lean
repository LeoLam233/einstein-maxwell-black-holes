import integration_tod3.RecoveryActualRotatingScalarRegisteredAcrossOriginalPhysicalAtlas
import integration_tod3.RecoveryActualFlatKillingAffine
import INPUT_FOUNDATION

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 PairedGeometry SpinClifford
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
variable {B M:Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

def knActualOriginalSectionCovector (A:ActualSpatialMetricAtlas B) (σ:B→M)
    (η:(x:M)→TVec x→L[ℝ]ℝ) (q:B) (z:SpaceModel):Tangent:=
  fun i=>η (σ ((A.chart q).symm z)) (mfderiv CutModel STModel (σ∘(A.chart q).symm) z (endUnitAxis i))

theorem kn_actual_pulling_one_original_spacetime_covector_to_the_same_true_section_produces_all_native_shift_component_transitions_without_a_registration_axiom
    (A:ActualSpatialMetricAtlas B) (σ:B→M) (η:(x:M)→TVec x→L[ℝ]ℝ)
    (sm:∀q z,z∈(A.chart q).target→MDifferentiableAt CutModel STModel (σ∘(A.chart q).symm) z):
    ActualRecoveryGenuineSpatialCovector A (knActualOriginalSectionCovector A σ η):=by
  intro i j x hx
  obtain ⟨ix,jx⟩:=hx
  let I:=A.chart i
  let J:=A.chart j
  let z:=I x
  let v:=J x
  let T:=A.transition i j
  let f:=σ∘I.symm
  let g:=σ∘J.symm
  have ver:T z=v:=A.transition_reads ix
  have near:Tendsto I.symm (𝓝 z) (𝓝 x):=by
    have r:=I.symm.continuousOn.continuousAt (I.open_target.mem_nhds (I.map_source ix))
    change Tendsto I.symm (𝓝 z) (𝓝 (I.symm (I x))) at r
    rwa [I.left_inv ix] at r
  have germ:f=ᶠ[𝓝 z]g∘T:=(near.eventually (J.open_source.mem_nhds jx)).mono (fun y hy=>by
    change σ (I.symm y)=σ (J.symm (J (I.symm y)))
    rw [J.left_inv hy])
  have dg:MDifferentiableAt CutModel STModel g (T z):=ver.symm ▸ sm j v (J.map_source jx)
  have mt:MDifferentiableAt CutModel CutModel T z:=mdifferentiableAt_iff_differentiableAt.mpr (A.transitionDiff i j x ⟨ix,jx⟩)
  have der:=germ.mfderiv_eq (I:=CutModel) (I':=STModel)
  rw [mfderiv_comp z dg mt,mfderiv_eq_fderiv,ver] at der
  let L:SpaceModel→L[ℝ]ℝ:= (η (σ x)).comp (mfderiv CutModel STModel g v)
  have use (y:SpaceModel):L y=∑b:Ix3,y b*L (endUnitAxis b):=by
    calc
      L y=L (∑i:Ix3,y i • endUnitAxis i):=congrArg (fun a:SpaceModel=>L a) (sum_smul_endUnitAxis y).symm
      _=∑i:Ix3,L (y i • endUnitAxis i):=map_sum L _ _
      _=∑i:Ix3,y i*L (endUnitAxis i):=by simp only [map_smul,smul_eq_mul]
  ext k
  change η (σ (I.symm (I x))) (mfderiv CutModel STModel f z (endUnitAxis k))=∑b:Ix3,actualNativeSpatialJacobian T z b k*η (σ (J.symm (J x))) (mfderiv CutModel STModel g v (endUnitAxis b))
  rw [I.left_inv ix,J.left_inv jx,der]
  change L (fderiv ℝ T z (endUnitAxis k))=_
  rw [use (fderiv ℝ T z (endUnitAxis k))]
  apply Finset.sum_congr rfl
  intro b _
  have E:L (endUnitAxis b)=η (σ x) (mfderiv CutModel STModel g v (endUnitAxis b)):=rfl
  rw [E]
  change _=actualSpatialTransferMatrix (fderiv ℝ T z) b k*_
  rw [actual_spatial_transfer_axis]

theorem kn_actual_the_mixed_row_of_one_stationary_spacetime_tensor_is_one_original_axial_scalar_on_the_whole_genuine_graph
    (A:ActualSpatialMetricAtlas B) (σ:B→M) (G:MetricField M) (T:(x:M)→TVec x) (u:B→ℝ)
    (smooth:∀q z,z∈(A.chart q).target→MDifferentiableAt CutModel STModel (σ∘(A.chart q).symm) z)
    (us:∀q z,z∈(A.chart q).target→DifferentiableAt ℝ (u∘(A.chart q).symm) z):
    let p:=knActualOriginalSectionCovector A σ (fun x=>G x (T x))
    let c:=actualRecoveryAtlasAxialScalar A u p
    ∀q z,z∈(A.chart q).target→ c∘(A.chart q).symm=ᶠ[𝓝 z]
      actualRecoveryAxialElectricRead (u∘(A.chart q).symm) (actualNativeRaiseCovector (A.metric q) (p q)):=by
  intro p c q z hz
  have pc:=kn_actual_pulling_one_original_spacetime_covector_to_the_same_true_section_produces_all_native_shift_component_transitions_without_a_registration_axiom A σ (fun x=>G x (T x)) smooth
  exact actual_recovery_registered_axial_scalar_has_true_germ_on_original_half A univ isOpen_univ u p pc (fun i y hy=>us i y hy.1) q z ⟨hz,mem_univ _⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_mixed_row_of_one_stationary_spacetime_tensor_is_one_original_axial_scalar_on_the_whole_genuine_graph
