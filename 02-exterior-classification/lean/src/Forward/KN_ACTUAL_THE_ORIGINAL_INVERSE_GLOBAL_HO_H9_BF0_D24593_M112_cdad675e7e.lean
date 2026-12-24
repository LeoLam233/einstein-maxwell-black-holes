import integration_tod3.RestActualNativeInverseAmbientWindow
import integration_tod3.RestActualHarmonicDensityUnderInverseChart
import integration_tod3.StationaryActualCoordinateEM
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
local notation "E" => SpaceTimeModel
variable {M S Y:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ Y]

omit [IsManifold CutModel ∞ Y] in
theorem kn_actual_a_true_regular_native_stationary_product_generates_its_full_original_ambient_metric_jets_connection_and_Lorentz_signature_in_the_native_chart_of_the_matching_physical_event_without_a_second_regularity_assumption
    (H:ClassificationInput (M:=M) (S:=S)) (W:ℝ×Y≃H.actualOutsideOpen)
    (e:OpenPartialHomeomorph Y SpaceModel) (c:ℝ) (c0:c≠0)
    (ws:ContMDiff (RModel.prod CutModel) STModel ∞ W) (wi:ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (ec:ContMDiffOn CutModel NativeSpaceModel ∞ e e.source) (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (B:MetricField M) (bs:∀p:M,∀u v:TVec p,B p u v=B p v u)
    (Ω:Set E) (op:IsOpen Ω) (G:Cov2) (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) Ω)
    (gl:∀z∈Ω,(G z).det<0) (y:E) (hy:y∈Ω) (ey:restActualGraphProjection y∈e.target):
    let s:=fun z:E=>(restMassActualProductChartRead W e c z).val
    let p:=s y
    let χ:=extChartAt STModel p
    let x:=χ p
    let g:=coordTensor B p
    EqOn (restMassActualNativeSpacetimeTensorPull s B) G Ω →
      MetricConnectionAt g x ∧ (g x).det<0 ∧ MetricJetAt g x ∧
      ∃V:Set E,IsOpen V ∧ x∈V ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) V) ∧ ∀z∈V,(g z).det<0:=by
  intro s p χ x g same
  obtain ⟨V,k,vo,Vb,ks,_,unit,mem,read,_,coord⟩:=rest_mass_actual_product_native_true_inverse_ambient_window
    (H:=H) W e c c0 ws wi ec ei p
  have ps:p∈χ.source:=mem_extChartAt_source p
  have xp:χ.symm x=p:=χ.left_inv ps
  have xb:x∈{z|z∈χ.target∧χ.symm z∈H.outside}:=⟨χ.map_source ps,xp.symm ▸ (restMassActualProductChartRead W e c y).property⟩
  have eP:(⟨χ.symm x,xb.2⟩:H.actualOutsideOpen)=restMassActualProductChartRead W e c y:=Subtype.ext xp
  have xv:x∈V:=by
    apply (mem x xb).mpr
    rw [eP]
    change (W.symm (W (c*y 0,e.symm (restActualGraphProjection y)))).2∈e.source
    rw [W.symm_apply_apply]
    exact e.map_target ey
  have kx:k x=y:=by
    calc _=restMassActualProductChartWrite W e c ⟨χ.symm x,xb.2⟩:=read x xb xv
         _=y:=by rw [eP];exact rest_mass_actual_product_chart_read_write_exact W e c c0 y ey
  let U:=V∩k ⁻¹' Ω
  have Uo:IsOpen U:=ks.continuousOn.isOpen_inter_preimage vo op
  have xu:x∈U:=⟨xv,by change k x∈Ω;rw [kx];exact hy⟩
  have mu:MapsTo k U Ω:=fun _ hz=>hz.2
  have val(z:E)(hz:z∈U):g z=actualCoordinatePull k G z:=by
    calc _=actualCoordinatePull k (restMassActualNativeSpacetimeTensorPull s B) z:=coord B hz.1
         _=actualCoordinatePull k G z:=by
           change (actualChartJacobian k z).transpose*(restMassActualNativeSpacetimeTensorPull s B (k z))*actualChartJacobian k z=(actualChartJacobian k z).transpose*G (k z)*actualChartJacobian k z
           rw [same hz.2]
  have cj(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>g z i j) U:=by
    have q:=rest_actual_coordinate_pull_written_smooth G k U Ω Uo (ks.mono inter_subset_left) mu gs i j
    exact q.congr (fun z hz=>congrArg (fun T:FourMatrix=>T i j) (val z hz))
  have lor(z:E)(hz:z∈U):(g z).det<0:=by rw [val z hz];exact actual_coordinatePull_negative_det G k z (gl _ hz.2) (unit _ hz.1)
  have sym(z:E)(i j:Ix4):g z i j=g z j i:=by
    change B (χ.symm z) _ _=B (χ.symm z) _ _
    exact bs _ _ _
  exact ⟨actual_genericChartMetricConnectionAt g U Uo cj sym (fun z hz=>(lor z hz).ne) x xu,lor x xu,
    fun i j=>((cj i j).contDiffAt (Uo.mem_nhds xu)).differentiableAt (by simp),U,Uo,xu,cj,lor⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_regular_native_stationary_product_generates_its_full_original_ambient_metric_jets_connection_and_Lorentz_signature_in_the_native_chart_of_the_matching_physical_event_without_a_second_regularity_assumption
