import TOD2_FORWARD_KN_ACTUAL_SAME_MATCHED_ORIGINAL_DOC_GIVES_ONE_PHYSICAL_HODGE_AND_BOTH_SIGNED_CHARGE_PENCILS_M19
import integration_tod3.RestActualNativeProductElectrovac

/-! Maxwell closure on a nonextreme KN exterior must hold on the
actual exterior of a ball, not on an invented punctured extension.
Derive it in the same physical chart directly from H.equations. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology Tod4 Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem actual_original_Einstein_Maxwell_transfers_to_any_real_inverse_tensor_chart
    (H:ClassificationInput (M:=M) (S:=S)) (U:Set E) (o:IsOpen U) (F:ChartDiffeo H.outside U)
    (G A:Cov2) (neg:∀z∈U,(G z).det<0)
    (pair:∀z∈U,∀v w:E,let J:=mfderiv STModel STModel F.invFun z
      H.g (F.invFun z) (J v) (J w)=chartB G z v w ∧ H.F (F.invFun z) (J v) (J w)=chartB A z v w)
    (z:E) (hz:z∈U) : EinsteinMaxwellAt G A z := by
  let a:=F.invFun z
  let e:=extChartAt STModel a
  let V:=e.target
  let X:=U∩F.invFun ⁻¹' e.source
  let f:=e ∘ F.invFun
  have eo:IsOpen e.source:=isOpen_extChartAt_source a
  have vo:IsOpen V:=isOpen_extChartAt_target a
  have xo:IsOpen X:=F.inv_smooth.continuousOn.isOpen_inter_preimage o eo
  have zx:z∈X:=⟨hz,mem_extChartAt_source a⟩
  have sc:ContMDiffOn NativeSpaceTimeModel STModel ∞ F.invFun U:=F.inv_smooth
  have ec:ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source:=by
    simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt:ContMDiffOn STModel NativeSpaceTimeModel ∞ (extChartAt STModel a) (chartAt E a).source)
  have fc:ContDiffOn ℝ ∞ f X:=contMDiffOn_iff_contDiffOn.mp (ec.comp (sc.mono inter_subset_left) (fun _ h=>h.2))
  have into:MapsTo f X V:=fun _ h=>e.map_source h.2
  have read (t:E) (ht:t∈X):G t=actualCoordinatePull f (coordTensor H.g a) t ∧
      A t=actualCoordinatePull f (coordTensor H.F a) t:=by
    have cv (B:MetricField M):restMassActualNativeSpacetimeTensorPull F.invFun B t=actualCoordinatePull f (coordTensor B a) t:=
      rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient F.invFun B t a
        (sc.contMDiffAt (o.mem_nhds ht.1)) ht.2
    have eqG:G t=restMassActualNativeSpacetimeTensorPull F.invFun H.g t:=by
      ext i j
      exact (chartB_axes G t i j).symm.trans ((pair t ht.1 (eAxis i) (eAxis j)).1.symm)
    have eqF:A t=restMassActualNativeSpacetimeTensorPull F.invFun H.F t:=by
      ext i j
      exact (chartB_axes A t i j).symm.trans ((pair t ht.1 (eAxis i) (eAxis j)).2.symm)
    exact ⟨eqG.trans (cv H.g),eqF.trans (cv H.F)⟩
  have rk (t:E) (ht:t∈X):IsUnit (actualChartJacobian f t).det:=by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have eq:=congrArg Matrix.det (read t ht).1
    change (G t).det=((actualChartJacobian f t).transpose*coordTensor H.g a (f t)*actualChartJacobian f t).det at eq
    rw [Matrix.det_mul,zero,mul_zero] at eq
    exact (neg t ht.1).ne eq
  apply (norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs X xo G A _ _
    (fun t ht=>(read t ht).1) (fun t ht=>(read t ht).2) z zx).mpr
  exact norm_actual_EinsteinMaxwell_pulls_through_any_regular_written_chart (coordTensor H.g a) (coordTensor H.F a) f X V xo vo fc into rk
    (fun i j=>H.g_smooth a (eAxis i) (eAxis j)) (fun i j=>H.F_smooth a (eAxis i) (eAxis j))
    (norm_actual_original_coordTensor_metric_symmetric_of_signature H.g H.lorentz a)
    (fun y _=>norm_actual_original_coordTensor_alternates H.F H.F_alt a y)
    (norm_actual_original_coordTensor_metric_det_negative H.g H.lorentz a) (H.equations a) z zx

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_original_Einstein_Maxwell_transfers_to_any_real_inverse_tensor_chart
