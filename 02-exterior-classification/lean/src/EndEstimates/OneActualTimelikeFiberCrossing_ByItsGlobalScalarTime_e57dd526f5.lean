import C30RTod6ASingleTrueTimelikeFiberInTheStationaryRoomOfTheSameCompactMaximalADMZeroMeetsItsUncutOriginalGraphAtMostOnceWithoutAnAcausalityPostulate
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {T:Type*}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]

/-- Nonattainment of the true time-difference derivative on any single
actual timelike four-vector. The graph Gram and its future normal come
from the original native compact solution. The metric is stationary, so
its tangent obstruction still holds off the graph at any original time. -/
theorem c30rTod6_no_genuine_timelike_velocity_in_any_registered_original_native_chart_can_annihilate_the_time_minus_height_covector_of_the_same_compact_solution
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(p:T)(u:T→ᵇℝ)
 (C:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
 (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
 (lor:∀y∈(A.chart p).target,∃L:E≃L[ℝ]E,∀v b,chartB (D.metricAt s p) (actualAxisRepack.symm (0,y)) v b=graphMinkowskiPair (L v) (L b))
 (z v:E)(live:(actualAxisRepack z).2∈(A.chart p).target)(time:chartB (D.metricAt s p) z v v<0):
 let h:V→ℝ:=u∘(A.chart p).symm;let y:=(actualAxisRepack z).2
 (actualAxisRepack v).1≠fderiv ℝ h y (actualAxisRepack v).2:=by
 intro h y bad
 let G:=D.metricAt s p
 let O:Opens V:=⟨(A.chart p).target,(A.chart p).open_target⟩
 let j:=actualGraphTiltedRepackImmersion h
 let b:V:=(actualAxisRepack v).2
 have gauge:=c30rTod6_each_actual_compact_ADM_zero_already_pays_its_own_smooth_future_normal_induced_Gram_and_geometric_zero_trace_everywhere_in_the_uncut_original_stationary_room A D s p u C P zero O (fun _ a=>a) G h (fun _ _=>rfl) (fun _ _ _=>rfl) lor
 have dh:DifferentiableAt ℝ h y:=((C p).contDiffAt ((A.chart p).open_target.mem_nhds live)).differentiableAt (by simp)
 have leg:fderiv ℝ j y b=v:=by
   rw [show fderiv ℝ j y b=actualAxisRepack.symm (fderiv ℝ h y b,b) from actualGraph_same_tilted_repack_immersion_true_differential h y b dh]
   apply actualAxisRepack.injective
   rw [actualAxisRepack.apply_symm_apply];exact Prod.ext bad.symm rfl
 have frozen(z':E)(hz:(actualAxisRepack z').2=y):G z'=G (actualAxisRepack.symm (0,y)):=by
   simp only [G,ActualFillingNativeADMAtlas.metricAt,hz,ContinuousLinearEquiv.apply_symm_apply]
 have atj:G (j y)=G (actualAxisRepack.symm (0,y)):=frozen _ (by simp only [j,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply])
 have same:G z=G (j y):=(frozen _ rfl).trans atj.symm
 have tv:chartB G (j y) v v<0:=by
   have rw_:chartB G z v v=chartB G (j y) v v:=by simp only [chartB_eval,same]
   exact rw_ ▸ time
 obtain ⟨I,ib⟩:=lor y live
 have fr(a b:E):chartB G (j y) a b=graphMinkowskiPair (I a) (I b):=by
   calc
     _=chartB G (actualAxisRepack.symm (0,y)) a b:=by simp only [chartB_eval,atj]
     _=_:=ib a b
 let n:=(stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘j) y
 obtain ⟨_,_,unit,_,orth,_⟩:=gauge.2.2 y live
 have vn:v≠0:=by intro vv;rw [vv] at tv;simpa using tv
 have common:chartB G (j y) n v=0:=by rw [←leg];exact orth b
 have pos:=actualGraph_minkowski_orthogonal_to_unit_timelike_positive (I n) (I v)
   ((fr n n).symm.trans unit) ((fr n _).symm.trans common) (fun k=>vn (I.injective (k.trans I.map_zero.symm)))
 rw [fr] at tv;exact (not_lt_of_ge pos.le) tv

/-- This is one scalar Rolle argument on the *original* compact double;
only the moving tangent is read one native chart at a time. No periodic
angular orbit need be contained in a single coordinate image. -/
theorem c30rTod6_an_original_native_timelike_fiber_that_rotates_across_any_number_of_actual_charts_has_at_most_one_bounded_solution_height_on_the_same_compact_physical_sheet
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(u:T→ᵇℝ)
 (C:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
 (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
 (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v b,chartB (D.metricAt s p) (actualAxisRepack.symm (0,y)) v b=graphMinkowskiPair (L v) (L b))
 (q:ℝ→T)(time:ℝ→ℝ)(a b:ℝ)(ab:a<b)
 (qc:ContinuousOn q (Icc a b))(tc:ContinuousOn time (Icc a b))
 (motion:∀t∈Ioo a b,∃(p:T)(v:E),let e:=A.chart p
   let c:=fun r:ℝ=>actualAxisRepack.symm (time r,e (q r))
   q t∈e.source ∧ HasDerivAt c v t ∧ chartB (D.metricAt s p) (c t) v v<0):
 time a=u (q a)→time b≠u (q b):=by
 let F:=fun r:ℝ=>time r-u (q r)
 have fc:ContinuousOn F (Icc a b):=tc.sub (u.continuous.comp_continuousOn qc)
 have ne(t:ℝ)(ht:t∈Ioo a b):∃v:ℝ,HasDerivAt F v t ∧ v≠0:=by
   obtain ⟨p,v,src,dv,tv⟩:=motion t ht
   let e:=A.chart p
   let c:=fun r:ℝ=>actualAxisRepack.symm (time r,e (q r))
   let τ₀:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
   let π:E→L[ℝ]V:=(ContinuousLinearMap.snd ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
   let h:V→ℝ:=u∘e.symm
   have evt(r:ℝ):actualAxisRepack (c r)=(time r,e (q r)):=actualAxisRepack.apply_symm_apply _
   have live:π (c t)∈e.target:=by change (actualAxisRepack (c t)).2∈e.target;rw [evt];exact e.map_source src
   have dh:DifferentiableAt ℝ h (π (c t)):=((C p).contDiffAt (e.open_target.mem_nhds live)).differentiableAt (by simp)
   have derivative:HasDerivAt (fun r:ℝ=>τ₀ (c r)-h (π (c r))) (τ₀ v-fderiv ℝ h (π (c t)) (π v)) t:=
     (τ₀.hasFDerivAt.comp_hasDerivAt t dv).sub (dh.hasFDerivAt.comp_hasDerivAt t (π.hasFDerivAt.comp_hasDerivAt t dv))
   have qt:ContinuousAt q t:=qc.continuousAt (Icc_mem_nhds ht.1 ht.2)
   have near:∀ᶠ r in 𝓝 t,q r∈e.source:=qt (e.open_source.mem_nhds src)
   have same:F=ᶠ[𝓝 t](fun r:ℝ=>τ₀ (c r)-h (π (c r))):=by
     filter_upwards [near] with r hr
     change time r-u (q r)=(actualAxisRepack (c r)).1-u (e.symm (actualAxisRepack (c r)).2)
     rw [evt,e.left_inv hr]
   refine ⟨_,derivative.congr_of_eventuallyEq same,sub_ne_zero.mpr ?_⟩
   exact c30rTod6_no_genuine_timelike_velocity_in_any_registered_original_native_chart_can_annihilate_the_time_minus_height_covector_of_the_same_compact_solution A D s p u C P zero (lor p) (c t) v live tv
 have dh(t:ℝ)(ht:t∈Ioo a b):HasDerivAt F (deriv F t) t:=(ne t ht).choose_spec.1.differentiableAt.hasDerivAt
 intro left right
 have fe:F a=F b:=by change time a-u (q a)=time b-u (q b);rw [left,right,sub_self,sub_self]
 obtain ⟨t,ht,zr⟩:=exists_hasDerivAt_eq_zero ab fc fe dh
 obtain ⟨v,dv,nv⟩:=ne t ht
 exact nv (dv.deriv.symm.trans zr)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_no_genuine_timelike_velocity_in_any_registered_original_native_chart_can_annihilate_the_time_minus_height_covector_of_the_same_compact_solution
#print axioms EMClassification.C30RSeatEnds.c30rTod6_an_original_native_timelike_fiber_that_rotates_across_any_number_of_actual_charts_has_at_most_one_bounded_solution_height_on_the_same_compact_physical_sheet
