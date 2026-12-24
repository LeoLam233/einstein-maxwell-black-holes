import C30RTod6TheSameRealPhysicalTimelikeFiberIsReadTimelikeInEveryRegisteredInteriorChartOfItsOwnSharpCompactDoubleAtEveryParameterWithoutAnotherCausalAssumption
import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {T:Type*}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]

private theorem originalFiniteNativeDifferenceDerivativeAt6
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(u:T→ᵇℝ)
 (C:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
 (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
 (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v b,chartB (D.metricAt s p) (actualAxisRepack.symm (0,y)) v b=graphMinkowskiPair (L v) (L b))
 (q:ℝ→T)(time:ℝ→ℝ)(t:ℝ)(qt:ContinuousAt q t)
 (motion:∃(p:T)(v:E),let e:=A.chart p
   let c:=fun r:ℝ=>actualAxisRepack.symm (time r,e (q r))
   q t∈e.source ∧ HasDerivAt c v t ∧ chartB (D.metricAt s p) (c t) v v<0):
 ∃v:ℝ,HasDerivAt (fun r:ℝ=>time r-u (q r)) v t ∧ v≠0:=by
   let F:=fun r:ℝ=>time r-u (q r)
   obtain ⟨p,v,src,dv,tv⟩:=motion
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
   have near:∀ᶠ r in 𝓝 t,q r∈e.source:=qt (e.open_source.mem_nhds src)
   have same:F=ᶠ[𝓝 t](fun r:ℝ=>τ₀ (c r)-h (π (c r))):=by
     filter_upwards [near] with r hr
     change time r-u (q r)=(actualAxisRepack (c r)).1-u (e.symm (actualAxisRepack (c r)).2)
     rw [evt,e.left_inv hr]
   refine ⟨_,derivative.congr_of_eventuallyEq same,sub_ne_zero.mpr ?_⟩
   exact c30rTod6_no_genuine_timelike_velocity_in_any_registered_original_native_chart_can_annihilate_the_time_minus_height_covector_of_the_same_compact_solution A D s p u C P zero (lor p) (c t) v live tv
 
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The actual scalar equation of a retained native compact solution is
transverse in the measured material time: the same spacelike graph excludes
a timelike vector in its kernel. The unique root itself is jointly smooth
in all three receiving spatial variables. Its continuity, sign of the
derivative and any a-priori independent local roof are not assumptions. -/
theorem c30rTod6_the_own_unique_true_fiber_height_of_the_original_solved_sharp_double_is_jointly_smooth_on_the_entire_genuine_receiving_window_once_its_original_physical_velocity_is_timelike
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(P:OpenPartialHomeomorph Q T)
 (s ν σ:ℝ)(hs:s∈Icc (0:ℝ) 1)(u:T→ᵇℝ)
 (Creg:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
 (adm:D.pressureAdmissible ν u)(zero:actualFillingCompactADMPhysicalResidual A D ν u=0)
 (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v b,chartB (D.metricAt ν p) (actualAxisRepack.symm (0,y)) v b=graphMinkowskiPair (L v) (L b))
 (U:Opens V)(q:V×ℝ→Q)(h:V→ℝ):
 letI:=H.actualOrbitChartedSpace
 let Y:=fun (x:V)(t:ℝ)=>(N.product (σ*t,q (x,t))).val
 (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
   let a:=extChartAt CutModel p
   P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t':ℝ,
    D.metricAt ν (P p) (actualAxisRepack.symm (t',a y))=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t',a y)))→
 (∀x∈U,∀t:ℝ,σ*t=u (P (q (x,t))) ↔ t=h x)→
 (∀x∈U,let t:=h x
    q (x,t)∈P.source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t) ∧
    c30rOriginalF H (Y x t)<1 ∧ H.g (Y x t) (velocity (Y x) t) (velocity (Y x) t)<0)→
 ContDiffOn ℝ ∞ h U:=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro Y reg unique physical
 let F:=fun z:V×ℝ=>σ*z.2-u (P (q z))
 intro x hx
 let t:=h x
 let z:V×ℝ:=(x,t)
 let p:=q z
 let a:=extChartAt CutModel p
 let e:=A.chart (P p)
 obtain ⟨pt,qs,gap,causal⟩:=physical x hx
 have self:p∈a.source:=mem_extChartAt_source p
 have ss:=reg p p pt pt self
 have aP:a p∈e.target:=by rw [←ss.2.1];exact e.map_source ss.1
 have nearP:∀ᶠ w in 𝓝 z,q w∈P.source:=qs.continuousAt (P.open_source.mem_nhds pt)
 have nearA:∀ᶠ w in 𝓝 z,q w∈a.source:=qs.continuousAt ((isOpen_extChartAt_source p).mem_nhds self)
 have aq:ContDiffAt ℝ ∞ (a∘q) z:=by
   have ax:ContMDiffAt CutModel 𝓘(ℝ,V) ∞ a p:=by
     first | exact contMDiffAt_extChartAt' (mem_chart_source V p) | exact contMDiffAt_extChartAt' self
   exact contMDiffAt_iff_contDiffAt.mp (ax.comp z qs)
 have uc:ContDiffAt ℝ ∞ (u∘e.symm) (a p):=(Creg (P p)).contDiffAt (e.open_target.mem_nhds aP)
 have hull:(fun w:V×ℝ=>u (P (q w)))=ᶠ[𝓝 z] (u∘e.symm)∘(a∘q):=by
   filter_upwards [nearP,nearA] with w pw aw
   obtain ⟨sr,er,_⟩:=reg p (q w) pt pw aw
   change u (P (q w))=u (e.symm (a (q w)))
   rw [←er,e.left_inv sr]
 have FC:ContDiffAt ℝ ∞ F z:=(contDiff_const.mul contDiff_snd).contDiffAt.sub ((uc.comp z aq).congr_of_eventuallyEq hull)
 let line:=fun r:ℝ=>(x,r)
 have lc:ContMDiff RModel 𝓘(ℝ,V×ℝ) ∞ line:=contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)
 have qd:MDifferentiableAt RModel CutModel (q∘line) t:=(qs.mdifferentiableAt (by simp)).comp t (lc.mdifferentiableAt (by simp))
 have pc:ContinuousAt P ((q∘line) t):=P.continuousOn.continuousAt (P.open_source.mem_nhds pt)
 have pq:ContinuousAt (P∘q∘line) t:=by
   change Tendsto (P∘(q∘line)) (𝓝 t) (𝓝 (P ((q∘line) t)))
   exact pc.tendsto.comp qd.continuousAt.tendsto
 have motion:=c30rTod6_each_actual_original_timelike_fiber_of_the_retained_canonical_product_has_an_automatically_timelike_native_velocity_in_the_same_positive_chart_of_every_registered_sharp_ADM_double N Qe A D P s ν t hs (q∘line) (fun r:ℝ=>σ*r) reg pt qd ((hasDerivAt_id t).const_mul σ).differentiableAt gap causal
 obtain ⟨v,dv,nonzero⟩:=originalFiniteNativeDifferenceDerivativeAt6 A D ν u Creg adm zero lor (P∘q∘line) (fun r:ℝ=>σ*r) t pq motion
 have dl:HasDerivAt line (0,1) t:=(hasDerivAt_const t x).prodMk (hasDerivAt_id t)
 have df:HasDerivAt (F∘line) (fderiv ℝ F z (0,1)) t:=(FC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dl
 have nz:fderiv ℝ F z (0,1)≠0:=fun bad=>nonzero (dv.deriv.symm.trans (df.deriv.trans bad))
 have root:F z=0:=sub_eq_zero.mpr ((unique x hx t).2 rfl)
 let S₀:Set (V×ℝ):={w | F w=0}
 obtain ⟨g,gt,gs,rootg⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates S₀ x t F FC root nz (Eventually.of_forall (fun _=>Iff.rfl))
 have gn:Tendsto (fun y:V=>(y,g y)) (𝓝 x) (𝓝 z):=by
   have c:=continuousAt_id.prodMk gs.continuousAt
   simpa only [z,gt,id_eq] using c.tendsto
 have local_:h=ᶠ[𝓝 x]g:=by
   filter_upwards [U.isOpen.mem_nhds hx,gn.eventually rootg] with y hy ry
   have good:F (y,g y)=0:=ry.mpr rfl
   exact ((unique y hy (g y)).1 (sub_eq_zero.mp good)).symm
 exact (gs.congr_of_eventuallyEq local_).contDiffWithinAt

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_own_unique_true_fiber_height_of_the_original_solved_sharp_double_is_jointly_smooth_on_the_entire_genuine_receiving_window_once_its_original_physical_velocity_is_timelike
