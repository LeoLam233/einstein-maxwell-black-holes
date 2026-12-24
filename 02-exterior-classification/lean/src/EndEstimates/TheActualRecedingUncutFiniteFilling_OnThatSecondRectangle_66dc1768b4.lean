import C30RTod6OneActualMaximalFillingHasItsSameGeometricZeroGaugeAndTrueFutureNormalAtEveryRecenteredPositiveGravityAnnularPointWithoutAnotherMaximalityInput
import C30RTod6TheCenteredTimeAngleOfTheSameGraphInEveryActualFiniteEndZoomIsItsFullAnnularAngleOnTheOriginalUnchangedMaximalFilling
import C30RTod6TheGenuineCanonicalMaximalGraphThroughoutTheFullPositiveGravityAngularRoomPaysItsPhysicalTimeVectorAndClockAndUsesOnlyItsActualFutureNormal
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]

private theorem normalRecenterAtItsTrueSpatialCenter (x:V):
 c30rTod6TrueRindlerSpatialRecenter (x 0) (x 1,x 2) (endUnitAxis 0)=x:=by
 apply PiLp.ext; intro i; fin_cases i <;> simp [c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]

/-- Bring the rectangular central angle certificate on an actual physical page back to
every old buffered point. The new normal and zero mean curvature are constructed
by the true affine isometry from the same uncut filling; the possibly moving graph
on the centred box is not asked to solve a second equation. -/
theorem c30rTod6_the_actual_central_angle_of_the_original_material_rectangular_page_supplies_the_whole_uncut_graph_its_annular_price_from_only_its_own_original_future_normal_and_geometric_maximality
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (raw:ℝ→Cov2)(base:Opens E)(μ ν κ ε:ℝ)(a:Ω)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)
 (u:V→ℝ)(n:V→E)(U:Set V)(O₄:Opens E)(B R A m:ℝ)(Rp:0<R)(Ap:0<A)(φ:E→ℝ)
 (x:V)(rx:0<x 0):
 let r:=x 0;let b:Ω:=(x 1,x 2)
 let S₁:=c30rTod6TrueRindlerSpatialRecenter r b
 let g:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε a
 let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ (ε*r) (a+ε • b)
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let K:={y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤A ∧ |y 2|≤A}
 let j:=actualGraphTiltedRepackImmersion u
 let p:=actualGraphVerticalPhysicalSlope u
 c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q X raw base κ μ ν (ε*r) (a+ε • b) Z φ→
 c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A m→
 (∀i k,ContDiffOn ℝ ∞ (fun z=>g z i k) O₄)→(∀z∈O₄,(g z).det≠0 ∧ (g z).transpose=g z)→
 IsOpen U→x∈U→MapsTo j U O₄→ContDiffOn ℝ ∞ u U→ContDiffOn ℝ ∞ n U→
 (∀y∈U,IsUnit (actualGraphImmersionNativeH g j y).det ∧ chartB g (j y) (n y) (n y)= -1 ∧
   (∀v,chartB g (j y) (n y) (fderiv ℝ j y v)=0) ∧ chartB g (j y) (n y) (eAxis 0)<0 ∧
   actualGraphImmersionMaximalGauge g j n y=0)→
 MapsTo S₁ K U→(∀y∈K,|u (S₁ y)|≤B)→0<graphActualClockSquare g (axisRead 0) (j x)→
 0<stationaryGraphPressure g p (j x) ∧ stationaryGraphNormalCoord g p (j x)=n x ∧
 -chartB g (j x) (n x) (graphActualTemporalObserver g (axisRead 0) (j x))≤m:=by
 intro r b S₁ g G Z K j p geo cap gs gy ou xu jo us ns phys cov height clock
 let v:=u∘S₁
 let J:=actualGraphTiltedRepackImmersion v
 let n₁:=fun q=>c30rTod6TrueRindlerAffineScale r⁻¹ (r • n (S₁ q))
 let c:V:=endUnitAxis 0
 have sc:S₁ c=x:=normalRecenterAtItsTrueSpatialCenter x
 have cs:=c30rTod6_the_two_physical_maximal_graph_writers_of_a_finite_recentering_are_literally_the_same_immersion_composed_with_its_nonsingular_spatial_reader r rx b u
 have ss:ContDiff ℝ ∞ S₁:=cs.2.1
 obtain ⟨W,zw,_,all⟩:=geo
 obtain ⟨hS,_,hData⟩:=all s hs
 let D:Set V:=S₁ ⁻¹' U
 have od:IsOpen D:=ou.preimage ss.continuous
 have vs:ContDiffOn ℝ ∞ v D:=us.comp ss.contDiffOn (fun _ q=>q)
 have js:ContinuousOn J D:=actualAxisRepack.symm.continuous.comp_continuousOn
   (vs.continuousOn.prodMk continuousOn_id)
 let D':Set V:=D∩J ⁻¹' (W:Set E)
 have od':IsOpen D':=js.isOpen_inter_preimage od W.isOpen
 have l:D'⊆D:=inter_subset_left
 have rs:ContDiffOn ℝ ∞ (fun _ : V=>r) D':=contDiffOn_const
 have obs:ContDiffOn ℝ ∞ (n∘S₁) D':=ns.comp ss.contDiffOn (fun _ h=>l h)
 have nt:ContDiffOn ℝ ∞ n₁ D':=
   (c30rTod6TrueRindlerAffineScale r⁻¹).contDiff.comp_contDiffOn
    (rs.smul obs)
 obtain ⟨_,_,_,_,_,_,coords,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A Rp Ap
 have incl:K⊆D':=by
   intro q qk
   exact ⟨cov qk,zw ⟨abs_le.mp (height q qk),(coords q).mp qk⟩⟩
 have transition(q:V)(hq:q∈D'):
    0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope v) (J q) ∧
    stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope v) (J q)=n₁ q ∧
    chartB G (J q) (n₁ q) (n₁ q)= -1 ∧
    (∀u',chartB G (J q) (n₁ q) (fderiv ℝ J q u')=0) ∧
    chartB G (J q) (n₁ q) (eAxis 0)<0 ∧ actualGraphImmersionMaximalGauge G J n₁ q=0:=by
   have src:S₁ q∈U:=hq.1
   obtain ⟨gram,unit,orth,fu,z⟩:=phys (S₁ q) src
   obtain ⟨pr,id,un,oo,hand,me⟩:=c30rTod6_the_same_actual_positive_gravity_filling_pays_its_centered_metric_gauge_and_entire_future_unit_normal_from_the_original_solution_alone
    X (c30rGlobalSharpTensor Q s) μ ν κ ε r rx a b u n q O₄ W O₄.isOpen W.isOpen
    gs (fun y yh=>(gy y yh).1) (fun y yh=>(gy y yh).2) hS
    (fun y yh=>(hData y yh).1.ne_zero) (fun y yh=>(hData y yh).2.1) (jo src) hq.2
    (us.contDiffAt (ou.mem_nhds src)) gram unit orth fu
   exact ⟨pr,id,un,oo,hand,by rw [me,z,mul_zero]⟩
 have cen0:c 0=1:=by simp [c,endUnitAxis]
 have cen1:c 1=0:=by simp [c,endUnitAxis]
 have cen2:c 2=0:=by simp [c,endUnitAxis]
 have ck:c∈K:=by
   change |c30rTod5FiniteComparisonLog R c|≤R ∧ |c 1|≤A ∧ |c 2|≤A
   have eh:Real.exp (-R-1)≤1:=Real.exp_le_one_iff.mpr (by linarith only [Rp])
   have hz:c30rTod5FiniteComparisonLog R c=0:=by unfold c30rTod5FiniteComparisonLog; rw [cen0,max_eq_right eh,Real.log_one]
   rw [hz,cen1,cen2,abs_zero]
   exact ⟨Rp.le,Ap.le,Ap.le⟩
 have mid:=cap D' v n₁ od' incl (vs.mono l) nt height
   (fun q qh=>let d:=transition q qh; ⟨d.2.2.1,d.2.2.2.1,d.2.2.2.2.2,d.2.2.2.2.1⟩)
   c cen0 cen1 cen2
 obtain ⟨_,unit,orth,fu,_⟩:=phys x xu
 obtain ⟨eqp,eqn,_⟩:=c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
   g u x ((us.contDiffAt (ou.mem_nhds xu)).differentiableAt (by simp)) (n x) (gy _ (jo xu)).2
   (isUnit_iff_ne_zero.mpr (gy _ (jo xu)).1) unit orth (neg_pos.mpr fu)
 have pos:0<stationaryGraphPressure g p (j x):=by rw [eqp];exact sq_pos_of_pos (inv_pos.mpr (neg_pos.mpr fu))
 have dif:DifferentiableAt ℝ u (S₁ c):=sc.symm ▸ (us.contDiffAt (ou.mem_nhds xu)).differentiableAt (by simp)
 have lift:=c30rTod6_the_center_angle_in_the_true_moving_rindler_zoom_is_the_original_maximal_graph_angle_at_that_same_cut_point_with_its_own_differential X (c30rGlobalSharpTensor Q s) μ ν κ ε r rx a b u c dif
 have det:IsUnit (g (j (S₁ c))).det:=sc.symm ▸ isUnit_iff_ne_zero.mpr (gy _ (jo xu)).1
 have hpos:0<stationaryGraphPressure g p (j (S₁ c)):=sc.symm ▸ pos
 have hclock:0<graphActualClockSquare g (axisRead 0) (j (S₁ c)):=sc.symm ▸ clock
 have eq:= (lift det hpos hclock).2.2.2.2
 change -chartB G (J c) (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope v) (J c)) (graphActualTemporalObserver G (axisRead 0) (J c)) =
   -chartB g (j (S₁ c)) (stationaryGraphNormalCoord g p (j (S₁ c))) (graphActualTemporalObserver g (axisRead 0) (j (S₁ c))) at eq
 rw [(transition c (incl ck)).2.1,sc,eqn] at eq
 exact ⟨pos,eqn,eq ▸ mid⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_central_angle_of_the_original_material_rectangular_page_supplies_the_whole_uncut_graph_its_annular_price_from_only_its_own_original_future_normal_and_geometric_maximality
