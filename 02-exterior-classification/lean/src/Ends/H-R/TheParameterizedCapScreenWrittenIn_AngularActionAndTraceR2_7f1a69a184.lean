import C30RSeatEndsTheAngularAreaAndTrueHorizontalNormalDensityOfAllCanonicalErnstParametersBelongToTheExactFourMetricInTheActualOriginalDegenerateCorotatingEventR2
import C30RSeatEndsTheGenuineStationaryAngularMotionOfTheOriginalExtremeMaterialCapPreservesEveryCanonicalRankOneScreenAndCarriesItsPhysicalCorotatingDriftAtEveryTime
import C30RSeatEndsTheHorizonNormOfTheTrueAngularGeneratorIsNonnegativeAndSmoothInEveryNativeFrameOfItsOwnDegenerateSharpScreenR3
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)


theorem the_stationary_time_derivative_in_the_real_gaussian_launch_coordinates_is_the_native_differential_of_the_same_chart_applied_to_the_original_stationary_generator
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(p0:∀x,P (0,x)=x)(i:C)(z:Ω)(zt:z∈(chartAt Ω i).target):
 let e:=chartAt Ω i
 let read:=fun w:ℝ×Ω=>e (P (w.1,e.symm w.2))
 let gen:=fun y:Ω=>fderiv ℝ read (0,y) (1,0)
 let X:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>P (t,x)) 0 (1:ℝ)
 ContDiffAt ℝ ∞ gen z ∧ gen z=mfderiv PC PC e (e.symm z) (X (e.symm z)):=by
 intro e read gen X
 have inv:ContMDiffAt PC PC ∞ e.symm z:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds zt)
 have forward:ContMDiffAt PC PC ∞ e (P (0,e.symm z)):=by
   rw [p0];exact (contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds (e.map_target zt))
 have in':ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun w:ℝ×Ω=>P (w.1,e.symm w.2)) (0,z):=
   ps.contMDiffAt.comp _ ((contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk (inv.comp _ (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)))
 have rr:ContDiffAt ℝ ∞ read (0,z):=contMDiffAt_iff_contDiffAt.mp (forward.comp (0,z) in')
 refine ⟨(((rr.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp z (contDiffAt_const.prodMk contDiffAt_id)),?_⟩
 let c:=fun t:ℝ=>P (t,e.symm z)
 have c₀:c 0=e.symm z:=p0 _
 have cS:ContMDiff RModel PC ∞ c:=ps.comp (contMDiff_id.prodMk contMDiff_const)
 have pair:HasDerivAt (fun t:ℝ=>(t,z)) (1,0) 0:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
 have actual:HasDerivAt (e∘c) (gen z) 0:=(rr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(t,z)) (0:ℝ) pair
 have cd:=((forward.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (cS.mdifferentiableAt (by simp)).hasMFDerivAt)
 have md:HasDerivAt (e∘c) (mfderiv PC PC e (c 0) (mfderiv RModel PC c 0 (1:ℝ))) 0:=(hasMFDerivAt_iff_hasFDerivAt.mp cd).hasDerivAt
 have Eq:=actual.unique md
 change gen z=mfderiv PC PC e (c 0) (X (e.symm z)) at Eq
 let value:=fun a:C=>(mfderiv PC PC e a (show Ω from X (e.symm z)):Ω)
 exact Eq.trans (congrArg value c₀)


private theorem realChartTargetDerivativeIdentity
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 (i:C)(z:Ω)(zt:z∈(chartAt Ω i).target)(v:Ω):
 let e:=chartAt Ω i
 mfderiv PC PC e (e.symm z) (mfderiv PC PC e.symm z v)=v:=by
 intro e
 have g:((e:C→Ω)∘(e.symm:Ω→C))=ᶠ[𝓝 z] id:=by
   filter_upwards [e.open_target.mem_nhds zt] with y hy using e.right_inv hy
 have sh:ContMDiffAt PC PC ∞ (e:C→Ω) (e.symm z):=
   (contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds (e.map_target zt))
 have dh:ContMDiffAt PC PC ∞ (e.symm:Ω→C) z:=
   (contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds zt)
 have c:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(e:C→Ω)) (f:=(e.symm:Ω→C)) z (sh.mdifferentiableAt (by simp)) (dh.mdifferentiableAt (by simp)) v
 rw [g.mfderiv_eq,mfderiv_id] at c
 exact c.symm

/-- On each actual angular launch ball the abstract stationary slice,
after the Ernst rank-one modification, is exactly the coordinate tensor
in the original four-dimensional limiting solution. This computes the
screen on arbitrary native coordinate legs, not just on a chosen axis. -/
theorem the_genuine_degenerate_positive_parameter_cap_screen_reads_every_material_tangent_in_the_actual_launch_chart_as_the_same_angular_form_used_by_the_original_scaled_four_metric
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(id0:∀x,P (0,x)=x)
 (tr:C→ℝ×ℝ×ℝ)(i:C)(z:Ω)(live:z∈Metric.ball (chartAt Ω i i) (A i).d)(s:ℝ):
 let e:=chartAt Ω i
 let x:=e.symm z
 let d:=mfderiv PC PC (e.symm:Ω→C) z
 let X:=mfderiv RModel PC (fun t:ℝ=>P (t,x)) 0 (1:ℝ)
 let γ:=actualOriginalChargedTangentGram A x
 let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection z)
 let Y:=fderiv ℝ (fun t:ℝ×Ω=>e (P (t.1,e.symm t.2))) (0,z) (1,0)
 let u:=tr x
 let l:=actualAngularCapJitter s
 let q:=γ X X
 let Hs:=actualAngularCapCanonicalFactor s q u.1 u.2.1 u.2.2
 let F:=actualExtremeSharpCanonicalAngularWeight s (g Y Y) u.1 u.2.1 u.2.2
 Hs=F ∧ q=g Y Y ∧ ∀v w:Ω,
 (F • c30rTod5NativeSharpEndScreen g Y ((1-s)/(1+s))) v w=
 Hs*(γ (d v) (d w)-l*(2+l*q)/(1+l*q)^2*γ X (d v)*γ X (d w)):=by
 intro e x d X γ g Y u l q Hs F
 have zt:z∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall live))
 have xs:x∈e.source:=e.map_target zt
 have ex:e x=z:=e.right_inv zt
 have deep:e x∈Metric.ball (e i) (A i).d:=ex.symm ▸ live
 have gramChart(a b:TangentSpace PC x):γ a b=g (mfderiv PC PC e x a) (mfderiv PC PC e x b):=by
   have hh:=every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative A i x xs deep a b
   change γ a b=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (e x)) _ _ at hh
   simpa only [ex] using hh
 have yi:Y=mfderiv PC PC e x X:=(the_stationary_time_derivative_in_the_real_gaussian_launch_coordinates_is_the_native_differential_of_the_same_chart_applied_to_the_original_stationary_generator P ps id0 i z zt).2
 have sq:q=g Y Y:=by change γ X X=_; rw [gramChart,←yi]
 have h0:Hs=F:=by
   dsimp only [Hs,F]
   rw [sq]
   simp only [actualAngularCapCanonicalFactor,actualAngularCapCanonicalD,actualAngularCapJitter,actualExtremeSharpCanonicalAngularWeight,neg_div]
 have read(v:Ω):mfderiv PC PC e x (d v)=v:=realChartTargetDerivativeIdentity i z zt v
 have row(v:Ω):γ X (d v)=g Y v:=by rw [gramChart,read,←yi]
 have g0(v w:Ω):γ (d v) (d w)=g v w:=by rw [gramChart,read,read]
 refine ⟨h0,sq,?_⟩
 intro v w
 rw [h0,sq,row,row,g0]
 change F*(g v w-c30rTod5NativeEndRankCoefficient ((1-s)/(1+s)) (g Y Y)*(g Y v*g Y w))=_
 dsimp only [c30rTod5NativeEndRankCoefficient,l,actualAngularCapJitter]
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_degenerate_positive_parameter_cap_screen_reads_every_material_tangent_in_the_actual_launch_chart_as_the_same_angular_form_used_by_the_original_scaled_four_metric
