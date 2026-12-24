import C30RTod6OnOneActualPositiveEndSectorEveryTrueBaseUnitNormalOnEachSufficientlyShortFixedPhysicalSphereHasSmallLapseOnAllSufficientlyLateCompactMaximalFillings
import C30RTod6OneActualPositiveSharpFillingHasOneCanonicalHeightOnItsEntireRetainedCorotatingAnnulusForAllRadiiAndNotSeparateLocalGraphChoices
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

/-- A different total extension of the uniquely determined, uncut maximal graph
cannot change a single normal reading on a true fixed sphere. -/
theorem c30rTod6_the_physical_unit_normal_lapse_on_its_actual_meridian_depends_only_on_the_height_germ_and_keeps_the_very_same_original_event_and_all_three_tangents
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν κ ε:ℝ)(ep:0<ε)(y:Ω)(s:ℝ)(h u:V→ℝ)(x:V)(η:ℝ)
 (germ:h=ᶠ[𝓝 x]u):
 c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y s h x η ↔
 c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y s u x η:=by
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let q:P:=(ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))
 have atx:C q=x:=by
   apply PiLp.ext;intro i;fin_cases i <;>
    simp [q,C,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
 have cc:Continuous C:=(c30rTod6TrueNormalizedPositiveMeridianLinear ε).continuous.comp (continuous_id.sub continuous_const)
 have ct:Tendsto C (𝓝 q) (𝓝 x):=atx ▸ cc.continuousAt
 let readings:=fun (f:V→ℝ)(p:P)=>actualAxisRepack.symm
     (c30rTod6MovingTrueRindlerTime (fun r:P=>κ*f (C r)) p,
      c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace (fun r:P=>κ*f (C r)) p))
 have common:readings h=ᶠ[𝓝 q]readings u:=by
   filter_upwards [ct.eventually germ] with p hp
   change h (C p)=u (C p) at hp
   dsimp only [readings,c30rTod6MovingTrueRindlerTime,c30rTod6MovingTrueRindlerSpace]
   rw [hp]
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let check:=(fun (p:E)(L:P→L[ℝ]E)=>
     ∀v:TVec (X (F p)),c30rGlobalBaseTensor Qe s (X (F p)) v v= -1→
     (∀w:P,c30rGlobalBaseTensor Qe s (X (F p)) v (((mfderiv NativeSpaceTimeModel STModel X (F p)).comp F) (L w))=0)→
     |-c30rGlobalBaseTensor Qe s (X (F p)) v (H.T (X (F p)))|<η)
 change check (readings h q) (fderiv ℝ (readings h) q) ↔ check (readings u q) (fderiv ℝ (readings u) q)
 rw [common.self_of_nhds,common.fderiv_eq]

/-- The radius and the chart are chosen before any sequence of actual cuts.
This ensures that a pointwise normal comparison uses an interior germ of the
literal positive page, not a continuation of either roof off that page. -/
theorem c30rTod6_one_smaller_original_angular_and_depth_neighbourhood_keeps_the_germs_of_every_fixed_positive_sphere_on_the_same_original_page_of_all_late_fillings
 {Y:Type*}[TopologicalSpace Y](k:OpenPartialHomeomorph Y Ω)(y:Ω)(hy:y∈k.target)(v lo b width:ℝ)(bp:0<b)(wp:0<width):
 ∃c d:ℝ,0<c ∧ c≤b ∧ 0<d ∧ d≤width ∧
 ∀ε:ℝ,∀cuts s:ℕ→ℝ,Tendsto cuts atTop atTop→∀ρ∈Ioc (0:ℝ) d,∀ᶠ n in atTop,∀x:V,
 (s n,(y.1+ε*x 1,y.2+ε*x 2))∈closedBall (v,y) c→ε*x 0=ρ→x∈c30rTod6EntireOriginalMovingAnnulus k y ε (cuts n) lo:=by
 obtain ⟨t,tp,sch⟩:=Metric.mem_nhds_iff.mp (k.open_target.mem_nhds hy)
 let c:=min b (t/2)
 let d:=min width (Real.exp (-lo)/2)
 have cp:0<c:=lt_min bp (half_pos tp)
 have dp:0<d:=lt_min wp (half_pos (Real.exp_pos _))
 refine ⟨c,d,cp,min_le_left _ _,dp,min_le_left _ _,?_⟩
 intro ε cuts s goes ρ hρ
 have late:∀ᶠ n in atTop,-Real.log ρ<cuts n:=goes.eventually (eventually_gt_atTop _)
 filter_upwards [late] with n hn
 intro x hx eq
 have lower:Real.exp (-(cuts n))<ρ:=by
   calc Real.exp (-(cuts n))<Real.exp (Real.log ρ):=Real.exp_lt_exp.mpr (by linarith)
        _=ρ:=Real.exp_log hρ.1
 have upper:ρ<Real.exp (-lo):=hρ.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos _)))
 let θ:Ω:=(y.1+ε*x 1,y.2+ε*x 2)
 have dist₁:max (dist (s n) v) (dist θ y)≤c:=mem_closedBall.mp hx
 have dt:dist θ y<t:=(le_max_right _ _).trans_lt (dist₁.trans_lt ((min_le_right _ _).trans_lt (half_lt_self tp)))
 refine ⟨⟨?_,?_⟩,sch (mem_ball.mpr dt)⟩
 · change Real.exp (-(cuts n))<ε*x 0
   rw [eq]
   exact lower
 · change ε*x 0<Real.exp (-lo)
   rw [eq]
   exact upper
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_physical_unit_normal_lapse_on_its_actual_meridian_depends_only_on_the_height_germ_and_keeps_the_very_same_original_event_and_all_three_tangents
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_smaller_original_angular_and_depth_neighbourhood_keeps_the_germs_of_every_fixed_positive_sphere_on_the_same_original_page_of_all_late_fillings
