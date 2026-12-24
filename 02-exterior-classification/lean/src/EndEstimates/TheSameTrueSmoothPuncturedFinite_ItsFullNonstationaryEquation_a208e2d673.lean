import C30RTod6TheActualFutureNormalOfTheSmoothTiltedFiniteGraphTransfersItsOwnZeroMaximalGaugeIntoTheNonstationarySpacetimeDivergenceWithoutAnExtraExtension
import C30RTod6TheGenuineClassicalNonstationaryGraphPaysTheWholeWeakTestWithItsPhysicalLowerTermOnItsOwnPositivePressureRoom
import C30RTod5TheActualPositiveGraphPressureSuppliesItsExactUnitNormalFutureRowAndAllThreeTangentOrthogonalities

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem tod6_the_measured_timelike_normal_of_the_limit_pays_its_induced_gram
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

/-- The limit supplied on the punctured collar was obtained by passing the
original *full*, nonstationary PDE to the limit. Recover its actual zero
extrinsic trace, for the original induced Gram and future normal. These are
the data which can be transported through the nonlinear regular regraph. -/
theorem c30rTod6_the_true_smooth_punctured_limit_solves_the_actual_geometric_maximal_equation_with_its_own_nonstationary_future_normal_and_induced_gram
 (G:Cov2)(h:V→ℝ)(O:Opens V)(W:Opens E)
 (gS:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)
 (gN:∀z∈W,(G z).det<0)(sym:∀z∈W,(G z).transpose=G z)
 (lor:∀z∈W,∃L:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (L a) (L b))
 (hs:ContDiffOn ℝ 2 h O):
 let j:=actualGraphTiltedRepackImmersion h
 let p:=actualGraphVerticalPhysicalSlope h
 let N:=stationaryGraphNormalCoord G p
 MapsTo j O W→(∀x∈O,0<stationaryGraphPressure G p (j x))→
 (∀x∈O,actualGraphTiltedWrittenJetResidual (fun i=>actualGraphVerticalFrozenJetFlux G i.succ)
 (actualGraphVerticalOriginalLowerSource G) (actualGraphFullJetDisplay h x) (graphCoreHessian h x)=0)→
 ∀x∈O,IsUnit (actualGraphImmersionNativeH G j x).det ∧
 chartB G (j x) (N (j x)) (N (j x))= -1 ∧ chartB G (j x) (N (j x)) (eAxis 0)<0 ∧
 (∀v,chartB G (j x) (N (j x)) (fderiv ℝ j x v)=0) ∧
 actualGraphImmersionMaximalGauge G j (N∘j) x=0:=by
 intro j p N jw pr law
 have frame(x:V)(hx:x∈O):=c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph G h x
   ((hs.contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by norm_num)) (sym _ (jw hx)) (isUnit_iff_ne_zero.mpr (gN _ (jw hx)).ne) (pr x hx)
 have ort(x:V)(hx:x∈O):∀v,chartB G (j x) (N (j x)) (fderiv ℝ j x v)=0:=(frame x hx).2.2
 intro x hx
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
 have det:=tod6_the_measured_timelike_normal_of_the_limit_pays_its_induced_gram G h x (hc.differentiableAt (by norm_num)) (N z) L chg unit.self_of_nhds (ort x hx)
 have join:=actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge G j N x reg jC nd unit ((O.isOpen.eventually_mem hx).mono (fun y hy=>ort y hy)) det
 let e:=actualAxisRepack
 let a:ℝ×V:=(h x,x)
 let Q:=actualGraphVerticalPhysicalFlux G p
 have gd:MetricJetAt G z:=fun i k=>((gS i k).contDiffAt (W.isOpen.mem_nhds wz)).differentiableAt (by simp)
 have FD(i:Ix4):DifferentiableAt ℝ (Q i) a:=by
   let t:=fun q:E=>chartVolumeDensity G q*N q i
   have td:DifferentiableAt ℝ t z:=(chartVolume_differentiable G z gd (gN z wz)).mul
     (stationaryGraphNormalCoord_differentiable G p z idc pd (pr x hx) i)
   change DifferentiableAt ℝ (t∘e.symm) a
   exact td.comp a e.symm.differentiableAt
 let F:=fun i:Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
 let J:=actualGraphFullJetDisplay h
 have rd(i:Ix3):Q i.succ∘actualGraphVerticalRead h=F i∘J:=
   funext (fun y=>actualGraph_frozen_jet_flux_same_true_regraph_slope G h i.succ y (h y))
 obtain ⟨A,ja,flux,_⟩:=actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives G W W.isOpen gS gN h x (jw hx) (pr x hx)
 have fD(i:Ix3):DifferentiableAt ℝ (F i) (J x):=
   ((flux i.succ).contDiffAt (A.isOpen.mem_nhds ja)).differentiableAt (by simp)
 have lawx:=law x hx
 rw [actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation F (actualGraphVerticalOriginalLowerSource G) h x
   (hc.differentiableAt (by norm_num)) ((hc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero) fD] at lawx
 have dz:chartVectorDivergence G N z=0:=by
   apply (actualGraph_vertical_native_spacetime_div_is_same_written_inhomogeneous_graph G p h x
     (hc.differentiableAt (by norm_num)) gd (sym z wz) (gN z wz) idc pd (pr x hx)).mpr
   change (∑i:Ix3,chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead h) x)=actualGraphVerticalSource Q h x
   rw [actualGraph_regraph_original_time_source_from_same_full_jet G h x FD]
   simpa only [rd,J] using sub_eq_zero.mp lawx
 exact ⟨det,(frame x hx).1,(frame x hx).2.1,ort x hx,join.symm.trans dz⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_smooth_punctured_limit_solves_the_actual_geometric_maximal_equation_with_its_own_nonstationary_future_normal_and_induced_gram
