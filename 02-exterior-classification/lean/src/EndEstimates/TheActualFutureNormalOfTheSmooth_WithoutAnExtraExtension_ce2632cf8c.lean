import C30RTod5GermLocalMetricConnectionR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_CHART_UNIT_NORMAL_DIVERGENCE_IS_THE_ORIGINAL_IMMERSION_MAXIMAL_GAUGE_R5
import TOD4_GRAPH_ACTUAL_TILTED_PHYSICAL_NORMAL_UNIT
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2
import integration_tod3.SpinActualPositiveOrthonormalFrame
import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2
import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem tod6_actual_native_tilted_Gram_is_nondegenerate_from_the_same_three_spacelike_legs
 (G:Cov2)(h:V→ℝ)(x:V)(hs:DifferentiableAt ℝ h x)
 (m:E)(L:E≃L[ℝ]E)(lor:∀u v,chartB G (actualGraphTiltedRepackImmersion h x) u v=graphMinkowskiPair (L u) (L v))
 (unit:chartB G (actualGraphTiltedRepackImmersion h x) m m= -1)
 (orth:∀v,chartB G (actualGraphTiltedRepackImmersion h x) m (fderiv ℝ (actualGraphTiltedRepackImmersion h) x v)=0):
 IsUnit (actualGraphImmersionNativeH G (actualGraphTiltedRepackImmersion h) x).det:=by
 let j:=actualGraphTiltedRepackImmersion h
 let D:=fderiv ℝ j x
 let B:=chartB G (j x)
 let a:=actualGraphImmersionNativeH G j x
 have bs(u v:E):B u v=B v u:=by rw [lor,lor];simp only [graphMinkowskiPair,mul_comm]
 have inj(v:V)(nz:v≠0):D v≠0:=by
   intro bad;apply nz
   have eq:=congrArg (fun u:E=>(actualAxisRepack u).2) bad
   rw [show D v=actualAxisRepack.symm (fderiv ℝ h x v,v) from actualGraph_same_tilted_repack_immersion_true_differential h x v hs] at eq
   simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero,Prod.snd_zero] using eq
 have positive(v:V)(vn:v≠0):0<B (D v) (D v):=by
   rw [lor]
   exact actualGraph_minkowski_orthogonal_to_unit_timelike_positive (L m) (L (D v))
    ((lor m m).symm.trans unit) ((lor m (D v)).symm.trans (orth v))
    (fun zero=>inj v vn (L.injective (zero.trans L.map_zero.symm)))
 have aq(v:Tangent)(vn:v≠0):0<spinPhysicalQuadratic a v:=by
   let w:V:=WithLp.toLp 2 v
   have nz:w≠0:=fun z=>vn (congrArg (fun t:V=>t.ofLp) z)
   have value:=positive w nz
   have expansion:w=∑i:Ix3,v i•endUnitAxis i:=(sum_smul_endUnitAxis w).symm
   rw [expansion] at value
   simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum] at value
   unfold spinPhysicalQuadratic
   convert value using 1
   apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro k hk
   change B (D (endUnitAxis i)) (D (endUnitAxis k))*v i*v k=v i*(v k*B (D (endUnitAxis k)) (D (endUnitAxis i)))
   rw [bs (D (endUnitAxis k)) (D (endUnitAxis i))];ring
 obtain ⟨coef,dp⟩:=actual_spin_coframe_gram_positive a (fun i k=>bs _ _) aq
 change IsUnit a.det;rw [←coef,Matrix.det_mul,Matrix.det_transpose]
 exact (isUnit_iff_ne_zero.mpr dp.ne').mul (isUnit_iff_ne_zero.mpr dp.ne')

/-- The actual geometric zero supplied by the same original normalized
graph in any physical writer suffices. One uses the true graph conormal
on its automatically open positive-pressure germ to obtain a unit
ambient extension; neither an extra PDE nor a whole-room pressure
hypothesis nor nondegeneracy of an unrelated immersion is imported. -/
theorem c30rTod6_the_same_original_finite_graph_normal_and_geometric_zero_gauge_pay_the_spacetime_divergence_of_its_own_explicit_extension_on_the_entire_positive_half
 (G:Cov2)(h:V→ℝ)(O:Opens V)(W:Opens E)
 (gS:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)
 (gN:∀z∈W,(G z).det<0)(sym:∀z∈W,(G z).transpose=G z)
 (lor:∀z∈W,∃L:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (L a) (L b))
 (hs:ContDiffOn ℝ 2 h O):
 let j:=actualGraphTiltedRepackImmersion h
 let p:=actualGraphVerticalPhysicalSlope h
 let N:=stationaryGraphNormalCoord G p
 MapsTo j O W→(∀x∈O,0<stationaryGraphPressure G p (j x))→
 (∀x∈O,∀v,chartB G (j x) (N (j x)) (fderiv ℝ j x v)=0)→
 (∀x∈O,actualGraphImmersionMaximalGauge G j (N∘j) x=0)→
 ∀x∈O,chartVectorDivergence G N (j x)=0:=by
 intro j p N jw pr ort zero x hx
 let z:=j x
 have wz:z∈W:=jw hx
 have reg:MetricConnectionAt G z:=(c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric G W W.isOpen gS (fun z hz=>(gN z hz).ne) sym).2.2 z wz
 have hc:ContDiffAt ℝ 2 h x:=hs.contDiffAt (O.isOpen.mem_nhds hx)
 have jC:ContDiffAt ℝ (1+1) j x:=actualAxisRepack.symm.contDiff.contDiffAt.comp x (hc.prodMk contDiffAt_id)
 have idc:MetricJetAt (fun q=>(G q)⁻¹) z:=fun i k=>
   ((actualMatrix_inverse_coefficient_contDiffOn (W:Set E) G gS (fun q hq=>(gN q hq).ne) i k).contDiffAt (W.isOpen.mem_nhds wz)).differentiableAt (by simp)
 have pd(i:Ix3):DifferentiableAt ℝ (fun q=>p q i) z:=by
   let proj:E→V:=fun w=>(actualAxisRepack w).2
   have pd:DifferentiableAt ℝ proj z:=differentiable_snd.differentiableAt.comp z actualAxisRepack.differentiableAt
   have atx:proj z=x:=by change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x;rw [actualAxisRepack.apply_symm_apply]
   have d:DifferentiableAt ℝ (fun y=>(fderiv ℝ h y) (endUnitAxis i)) x:=
     ((hc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const (endUnitAxis i))
   have same:(fun w=>p w i)=(fun y=>(fderiv ℝ h y) (endUnitAxis i))∘proj:=
     funext (fun w=>actualGraph_same_regraph_actual_slope_in_Appendix_axis h (proj w) i)
   rw [same];exact (atx.symm ▸ d).comp z pd
 have pc:ContinuousAt (stationaryGraphPressure G p) z:=by
   have f:DifferentiableAt ℝ (fun q=>∑i:Ix3,((G q)⁻¹) 0 i.succ*p q i) z:=by
     apply DifferentiableAt.fun_sum
     intro i _;exact (idc 0 i.succ).mul (pd i)
   have b:DifferentiableAt ℝ (fun q=>∑i:Ix3,∑k:Ix3,((G q)⁻¹) i.succ k.succ*p q i*p q k) z:=by
     apply DifferentiableAt.fun_sum;intro i _;apply DifferentiableAt.fun_sum;intro k _
     exact ((idc i.succ k.succ).mul (pd i)).mul (pd k)
   have sub:DifferentiableAt ℝ (fun q=>(0:ℝ)-((G q)⁻¹) 0 0) z:=(differentiableAt_const 0).sub (idc 0 0)
   exact ((sub.add (f.const_mul 2)).sub b).continuousAt
 have unit:∀ᶠ q in 𝓝 z,chartB G q (N q) (N q)= -1:=by
   filter_upwards [W.isOpen.eventually_mem wz,pc.tendsto.eventually (Ioi_mem_nhds (pr x hx))] with q hq pos
   exact actualGraph_written_same_physical_normal_is_unit G p q (sym q hq)
     (isUnit_iff_ne_zero.mpr (gN q hq).ne) (by rw [Matrix.transpose_nonsing_inv,sym q hq]) pos
 have nd:DifferentiableAt ℝ N z:=by
   have eq:N=fun q=>∑i:Ix4,N q i•eAxis i:=funext (fun q=>(sum_smul_eAxis (N q)).symm)
   refine (DifferentiableAt.fun_sum fun i _=>(stationaryGraphNormalCoord_differentiable G p z idc pd (pr x hx) i).smul (differentiableAt_const (c:=eAxis i))).congr_of_eventuallyEq (Eventually.of_forall (congrFun eq))
 obtain ⟨L,chg⟩:=lor z wz
 have det:=tod6_actual_native_tilted_Gram_is_nondegenerate_from_the_same_three_spacelike_legs G h x (hc.differentiableAt (by norm_num)) (N z) L chg unit.self_of_nhds (ort x hx)
 have join:=actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge G j N x reg jC nd unit ((O.isOpen.eventually_mem hx).mono (fun y hy=>ort y hy)) det
 exact join.trans (zero x hx)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_finite_graph_normal_and_geometric_zero_gauge_pay_the_spacetime_divergence_of_its_own_explicit_extension_on_the_entire_positive_half
