import TOD4_TOD5_GRAPH_ACTUAL_EACH_TRUE_TILTED_HEIGHT_HAS_ITS_OWN_OPEN_POSITIVE_JET_FOR_THE_FULL_PHYSICAL_FLUX_R6
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_SMOOTH_TILTED_FLUX_AND_TIME_SOURCE_RECOVER_THEIR_ORIGINAL_POINTWISE_LAW_R2

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The spacetime divergence of the *same normalized graph normal* is
zero. In a moving material observer its time slot survives; the
compact-support weak equation is therefore the full inhomogeneous one. -/
theorem c30rTod6_the_same_original_normal_with_zero_spacetime_divergence_gives_the_full_nonstationary_graph_equation_and_the_compact_weak_test_in_its_own_chart
 (G:Cov2)(h:V→ℝ)(O:Opens V)(W:Opens E)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
 (gN:∀z∈W,(G z).det<0)(sym:∀z∈W,(G z).transpose=G z)
 (hs:ContDiffOn ℝ 2 h O)
 (toW:MapsTo (actualStationaryGraphWrittenInclusion h) O W)
 (pos:∀x∈O,0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) (actualStationaryGraphWrittenInclusion h x))
 (div:∀x∈O,chartVectorDivergence G (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)) (actualStationaryGraphWrittenInclusion h x)=0):
 let F:=fun i:Ix3=>(actualGraphVerticalFrozenJetFlux G i.succ)∘actualGraphFullJetDisplay h
 let S:=actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay h
 (∀x∈O,(∑i:Ix3,chartDirectional (endUnitAxis i) (F i) x)=S x) ∧
 (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆O→
   (∫x,stationaryGraphWeakIntegrand (fun y i=>F i y) S φ x)=0):=by
 intro F S
 let e:=actualAxisRepack
 let j:=actualStationaryGraphWrittenInclusion h
 let p:=actualGraphVerticalPhysicalSlope h
 let Q:=actualGraphVerticalPhysicalFlux G p
 let N:=stationaryGraphNormalCoord G p
 have jC:=actualGraph_true_jet_C1_of_original_C2 O h hs
 have dS:∀i k,ContDiffOn ℝ ∞ (fun z=>(G z)⁻¹ i k) W:=
   actualMatrix_inverse_coefficient_contDiffOn (W:Set E) G gS (fun z hz=>(gN z hz).ne)
 have rd(i:Ix3):Q i.succ∘actualGraphVerticalRead h=F i:=
   funext (fun y=>actualGraph_frozen_jet_flux_same_true_regraph_slope G h i.succ y (h y))
 have law(x:V)(hx:x∈O):(∑i:Ix3,chartDirectional (endUnitAxis i) (F i) x)=S x:=by
   let z:=j x
   let a:ℝ×V:=(h x,x)
   have w:z∈W:=toW hx
   have gd:MetricJetAt G z:=fun i k=>((gS i k).contDiffAt (W.isOpen.mem_nhds w)).differentiableAt (by simp)
   have idc:MetricJetAt (fun q=>(G q)⁻¹) z:=fun i k=>((dS i k).contDiffAt (W.isOpen.mem_nhds w)).differentiableAt (by simp)
   have hc:ContDiffAt ℝ 2 h x:=hs.contDiffAt (O.isOpen.mem_nhds hx)
   have piD(i:Ix3):DifferentiableAt ℝ (fun w=>p w i) z:=by
     let proj:E→V:=fun w=>(e w).2
     have g: DifferentiableAt ℝ proj z:=differentiable_snd.differentiableAt.comp z e.differentiableAt
     have atx:proj z=x:=by change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x;rw [actualAxisRepack.apply_symm_apply]
     have d:DifferentiableAt ℝ (fun y=>(fderiv ℝ h y) (endUnitAxis i)) x:=
       ((hc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const (endUnitAxis i))
     have same:(fun w=>p w i)=(fun y=>(fderiv ℝ h y) (endUnitAxis i)) ∘ proj:=
       funext (fun w=>actualGraph_same_regraph_actual_slope_in_Appendix_axis h (proj w) i)
     rw [same];exact (atx.symm ▸ d).comp z g
   have FD(i:Ix4):DifferentiableAt ℝ (Q i) a:=by
     let t:=fun q:E=>chartVolumeDensity G q*N q i
     have td:DifferentiableAt ℝ t z:=(chartVolume_differentiable G z gd (gN z w)).mul
       (stationaryGraphNormalCoord_differentiable G p z idc piD (pos x hx) i)
     change DifferentiableAt ℝ (t∘e.symm) a
     exact td.comp a e.symm.differentiableAt
   have eq:=(actualGraph_vertical_native_spacetime_div_is_same_written_inhomogeneous_graph G p h x
     (hc.differentiableAt (by norm_num)) gd (sym z w) (gN z w) idc piD (pos x hx)).mp (div x hx)
   change (∑i:Ix3,chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead h) x)=actualGraphVerticalSource Q h x at eq
   rw [actualGraph_regraph_original_time_source_from_same_full_jet G h x FD] at eq
   simpa only [rd,S,Function.comp_apply] using eq
 have reg(x:V)(hx:x∈O):(∀i:Ix3,ContDiffAt ℝ 1 (F i) x) ∧ ContinuousAt S x:=by
   obtain ⟨B,inB,flux,source⟩:=actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives G W W.isOpen gS gN h x (toW hx) (pos x hx)
   have J:=jC.contDiffAt (O.isOpen.mem_nhds hx)
   exact ⟨fun i=>(((flux i.succ).contDiffAt (B.isOpen.mem_nhds inB)).of_le (by simp)).comp x J,
    (source.continuousOn.continuousAt (B.isOpen.mem_nhds inB)).comp J.continuousAt⟩
 exact ⟨law,actualGraph_written_nonstationary_source_is_same_appendix_test O F S
   (fun i x dx=>((reg x dx).1 i).contDiffWithinAt)
   (fun x dx=>(reg x dx).2.continuousWithinAt) law⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_normal_with_zero_spacetime_divergence_gives_the_full_nonstationary_graph_equation_and_the_compact_weak_test_in_its_own_chart
