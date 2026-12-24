import C30RTod6TheActualRecedingUncutFiniteFillingPaysItsAnnularAngleFromTheSingleRealRecentredEndRectangleWithNoNormalOrMaximalityCertificateOnThatSecondRectangle
import C30RTod6AllRecentredTrueRectangularTestsOfOneBufferedFiniteUncutAnnulusAlreadyFitACommonOriginalCompactSetAndEventuallyLieAboveEveryRecedingInnerCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]

private theorem actualGaugeReadsOneNormalValue (g:Cov2)(j n n':V→E)(x:V)(same:n x=n' x):
 actualGraphImmersionMaximalGauge g j n x=actualGraphImmersionMaximalGauge g j n' x:=by
 simp only [actualGraphImmersionMaximalGauge,actualGraphImmersionNativeK,actualGraphImmersionNativeKField,same]

attribute [local irreducible] chartB graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure

/-- Every sufficiently late member of the *one* actual increasing uncut family
pays the canonical geometric measurements on all of K. The sole geometric
normal and equation are those of the original filling. The one explicit
compact C contains exactly the test rectangles, and all indices beyond a
single N work at every point and every physical comparison parameter. -/
theorem c30rTod6_one_compact_family_of_real_uncut_positive_fillings_pays_its_geometric_normal_angle_and_original_maximality_at_every_point_of_the_entire_same_closed_buffer
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (raw:ℝ→Cov2)(base:Opens E)(μ ν κ ε:ℝ)(a:Ω)(K:Set V)(compact:IsCompact K)(pos:∀x∈K,0<x 0)
 (B R A m:ℝ)(rp:0<R)(ap:0<A)(φ:E→ℝ):
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let box:={y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤A ∧ |y 2|≤A}
 let S₁:=fun (x:V)=>c30rTod6TrueRindlerSpatialRecenter (x 0) (x 1,x 2)
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε a
 let page:=fun (x:V)(s:ℝ)=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ (ε*x 0) (a+ε • (x 1,x 2))
 (∀x∈K,c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q X raw base κ μ ν (ε*x 0) (a+ε • (x 1,x 2)) Z φ ∧
   ∀s∈Icc (0:ℝ) 1,c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle (page x s) B R A m)→
 ∃C:Set V,IsCompact C ∧ K⊆C ∧ (∀q∈C,∃x∈K,∃y∈box,S₁ x y=q) ∧
 ∀(U:ℕ→Set V),(∀j,IsOpen (U j))→Monotone U→C⊆⋃j,U j→∃N,∀l≥N,∀s∈Icc (0:ℝ) 1,
 ∀(u:V→ℝ)(v:V→E)(O₄:Opens E),
 let g:=G s;let j:=actualGraphTiltedRepackImmersion u;let p:=actualGraphVerticalPhysicalSlope u
 let nc:=fun x=>stationaryGraphNormalCoord g p (j x)
 (∀i k,ContDiffOn ℝ ∞ (fun z=>g z i k) O₄)→(∀z∈O₄,(g z).det≠0 ∧ (g z).transpose=g z)→
 MapsTo j (U l) O₄→ContDiffOn ℝ ∞ u (U l)→ContDiffOn ℝ ∞ v (U l)→
 (∀y∈U l,IsUnit (actualGraphImmersionNativeH g j y).det ∧ chartB g (j y) (v y) (v y)= -1 ∧
   (∀w,chartB g (j y) (v y) (fderiv ℝ j y w)=0) ∧ chartB g (j y) (v y) (eAxis 0)<0 ∧
   actualGraphImmersionMaximalGauge g j v y=0)→
 (∀y∈C,|u y|≤B)→(∀x∈K,0<graphActualClockSquare g (axisRead 0) (j x))→
 ∀x∈K,0<stationaryGraphPressure g p (j x) ∧ nc x=v x ∧
 chartB g (j x) (nc x) (nc x)= -1 ∧ chartB g (j x) (nc x) (eAxis 0)<0 ∧
 (∀w,chartB g (j x) (nc x) (fderiv ℝ j x w)=0) ∧
 -chartB g (j x) (nc x) (graphActualTemporalObserver g (axisRead 0) (j x))≤m ∧
 actualGraphImmersionMaximalGauge g j nc x=0:=by
 intro Z box S₁ G page actual
 obtain ⟨C,_,cc,_,_,covers,exactC,_,late⟩:=
   c30rTod6_all_true_recentred_spatial_tests_on_a_buffered_normalized_finite_end_annulus_remain_inside_one_actual_positive_compact_original_domain_above_all_late_receding_fillings K compact pos R A rp ap
 let e:V:=endUnitAxis 0
 have center(x:V):S₁ x e=x:=by
   apply PiLp.ext;intro i;fin_cases i <;> simp [S₁,e,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
 have eIn:e∈box:=by
   have e0:e 0=1:=by simp [e,endUnitAxis]
   have e1:e 1=0:=by simp [e,endUnitAxis]
   have e2:e 2=0:=by simp [e,endUnitAxis]
   have le:Real.exp (-R-1)≤1:=Real.exp_le_one_iff.mpr (by linarith only [rp])
   have hz:c30rTod5FiniteComparisonLog R e=0:=by unfold c30rTod5FiniteComparisonLog;rw [e0,max_eq_right le,Real.log_one]
   change |c30rTod5FiniteComparisonLog R e|≤R ∧ |e 1|≤A ∧ |e 2|≤A
   rw [hz,e1,e2,abs_zero];exact ⟨rp.le,ap.le,ap.le⟩
 have subset:K⊆C:=fun x hx=>center x ▸ covers x hx eIn
 refine ⟨C,cc,subset,exactC,?_⟩
 intro U op inc inside
 obtain ⟨N,space⟩:=late U op inc inside
 refine ⟨N,?_⟩
 intro l hl s hs u v O₄ g j p nc gs gy events us vs maximal ht clock x hx
 have xx:x∈U l:=center x ▸ space l hl x hx eIn
 obtain ⟨geo,angle⟩:=actual x hx
 obtain ⟨pr,same,price⟩:=c30rTod6_the_actual_central_angle_of_the_original_material_rectangular_page_supplies_the_whole_uncut_graph_its_annular_price_from_only_its_own_original_future_normal_and_geometric_maximality H Q X raw base μ ν κ ε a s hs u v (U l) O₄ B R A m rp ap φ x (pos x hx) geo (angle s hs) gs gy (op l) xx events us vs maximal (space l hl x hx) (fun y hy=>ht _ (covers x hx hy)) (clock x hx)
 have read:nc x=v x:=same
 obtain ⟨_,unit,orth,hand,z⟩:=maximal x xx
 refine ⟨pr,read,?_,?_,?_,?_,(actualGaugeReadsOneNormalValue g j nc v x read).trans z⟩
 · rw [read];exact unit
 · rw [read];exact hand
 · rw [read];exact orth
 · rw [read];exact price

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_compact_family_of_real_uncut_positive_fillings_pays_its_geometric_normal_angle_and_original_maximality_at_every_point_of_the_entire_same_closed_buffer
