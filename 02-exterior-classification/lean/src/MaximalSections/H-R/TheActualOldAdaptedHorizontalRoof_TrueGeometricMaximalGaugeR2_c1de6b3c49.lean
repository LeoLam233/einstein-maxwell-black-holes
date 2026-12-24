import C30RTod5GermLocalMetricConnectionR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_CHART_UNIT_NORMAL_DIVERGENCE_IS_THE_ORIGINAL_IMMERSION_MAXIMAL_GAUGE_R5
import integration_tod3.RestActualMetricProducedFoliationNormal
import integration_tod3.RestActualTrueHarmonicSlice

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- The genuine original graph-adapted stationary chart already
provides its own smooth unit normal from its induced spatial metric.
The zero divergence paid by the old maximal flux is exactly the
immersed maximality in this same metric and on the same zero roof. -/
theorem c30rTod5_the_actual_adapted_horizontal_old_section_with_zero_normal_divergence_has_its_same_smooth_future_normal_and_zero_geometric_gauge
    (G:Cov2)(O:Set V)(D:Set E)(Oo:IsOpen O)(Do:IsOpen D)
    (GS:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) D)
    (det:∀z∈D,(G z).det<0)(sym:∀z∈D,(G z).transpose=G z)
    (sp:∀z∈D,0<(restMassPhysicalSpatialBlock G z).det)
    (toD:MapsTo (restTimeWrittenSlice 0) O D)
    (maximal:∀x∈O,chartVectorDivergence G (restMassTrueGraphNormal G) (restTimeWrittenSlice 0 x)=0):
    let j:=restTimeWrittenSlice (0:ℝ)
    let n:=restMassTrueGraphNormal G∘j
    ContDiffOn ℝ ∞ n O ∧
    ∀x∈O,chartB G (j x) (n x) (n x)= -1 ∧
      (∀w,chartB G (j x) (n x) (fderiv ℝ j x w)=0) ∧
      chartB G (j x) (n x) (eAxis 0)<0 ∧
      (actualGraphImmersionNativeH G j x).det>0 ∧
      actualGraphImmersionMaximalGauge G j n x=0:=by
  intro j n
  let N:=restMassTrueGraphNormal G
  have jS:ContDiff ℝ ∞ j:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have nS:ContDiffOn ℝ ∞ N D:=(rest_mass_true_graph_lapse_and_normal_smooth G D GS det sp).2
  obtain ⟨_,_,C⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric
    G D Do GS (fun z Z=>(det z Z).ne) sym
  have full(z:E)(Z:z∈D):=rest_mass_true_graph_normal_really_future_and_unit G z (C z Z) (det z Z) (sp z Z)
  have ort(x:V)(X:x∈O)(w:V):chartB G (j x) (n x) (fderiv ℝ j x w)=0:=by
    let P:=chartB G (j x) (n x)
    let J:=restSpatialToSpaceTime
    have a: w=∑i:Ix3,w i • endUnitAxis i:=(sum_smul_endUnitAxis w).symm
    rw [(rest_time_written_slice_hasFDerivAt 0 x).fderiv]
    change P (J w)=0
    rw [a,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,rest_spatial_to_true_axes]
    have ni:=((full (j x) (toD X)).2.2.2 i.succ)
    have nz:P (eAxis i.succ)=0:=by
      have v:=Fin.succ_ne_zero i
      simpa only [writtenKillingOne,P,n,N,Function.comp_apply,if_neg v] using ni
    rw [nz,smul_zero]
  refine ⟨nS.comp jS.contDiffOn toD,?_⟩
  intro x X
  have Z:j x∈D:=toD X
  have h:actualGraphImmersionNativeH G j x=restMassPhysicalSpatialBlock G (j x):=by
    ext i k
    change chartB G (j x) (fderiv ℝ j x (endUnitAxis i)) (fderiv ℝ j x (endUnitAxis k))=G (j x) i.succ k.succ
    rw [(rest_time_written_slice_hasFDerivAt 0 x).fderiv,rest_spatial_to_true_axes,rest_spatial_to_true_axes]
    simp [chartB_eval,eAxis]
  have Dn:DifferentiableAt ℝ N (j x):=(nS.contDiffAt (Do.mem_nhds Z)).differentiableAt (by simp)
  have unit:∀ᶠ z in 𝓝 (j x),chartB G z (N z) (N z)= -1:=
    (Do.eventually_mem Z).mono (fun z M=>(full z M).2.2.1)
  have nb:chartB G (j x) (n x) (eAxis 0)= -restMassTrueGraphLapse G (j x):=by
    simpa only [writtenKillingOne,n,N,Function.comp_apply,if_true] using ((full (j x) Z).2.2.2 0)
  have hpos:0<(actualGraphImmersionNativeH G j x).det:=by rw [h];exact sp (j x) Z
  have m:=actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge
    G j N x (C (j x) Z) (jS.contDiffAt.of_le (by simp)) Dn unit
    ((Oo.eventually_mem X).mono (fun y Y=>ort y Y)) (isUnit_iff_ne_zero.mpr hpos.ne')
  have bf:chartB G (j x) (n x) (eAxis 0)<0:=by
    rw [nb]
    exact neg_lt_zero.mpr (full (j x) Z).1
  exact ⟨(full (j x) Z).2.2.1,ort x X,bf,hpos,m.symm.trans (maximal x X)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_adapted_horizontal_old_section_with_zero_normal_divergence_has_its_same_smooth_future_normal_and_zero_geometric_gauge
