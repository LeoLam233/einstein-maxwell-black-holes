import C30RSeatEndsTheTrueChargedGaussianLaunchGivesItsActualCompactSafeDiagonalSwitchJetOverEveryUnboundedTimeLineOfItsPhysicalParameterAndRatioAnnulusR5
import C30RTod5TheActualStationaryDegeneratePowerGraphsHaveBothStrictPhysicalCurvatureMarginsOnTheRealRatioBandR4
import C30RSeatEndsTheActualCanonicalExtremeParameterAndItsOriginalErnstTraceGiveTheExactStationaryDegenerateBarrierMatrixInEveryTrueNativeAngularComparisonChart
import NULL_AREA_CHART_GRADIENT_JET_R3
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Matrix.Norms.Elementwise Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]

private theorem determinant_of_the_native_barrier_screen (G:Ω→L[ℝ]Ω→L[ℝ]ℝ)(sy:∀u v,G u v=G v u):
    (originalCountedBarrierScreenMatrix G).det=originalSharpAngularGramDet G:=by
  simp [originalCountedBarrierScreenMatrix,originalSharpAngularGramDet,Matrix.det_fin_two]
  rw [sy ((0,1):Ω) (1,0)]
  ring

private theorem symmetry_of_the_canonical_comparison_bilinear (g:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(l H:ℝ)
   (sy:∀u v,g u v=g v u)(u v:Ω):
   (H • c30rTod5NativeSharpEndScreen g Y l) u v=(H • c30rTod5NativeSharpEndScreen g Y l) v u:=by
  change H*(g u v-c30rTod5NativeEndRankCoefficient l (g Y Y)*(g Y u*g Y v))=
    H*(g v u-c30rTod5NativeEndRankCoefficient l (g Y Y)*(g Y v*g Y u))
  rw [sy u v];ring

private theorem symmetry_in_the_real_stationary_comparison_model (α r:ℝ)(B:Matrix (Fin 2) (Fin 2) ℝ)
   (w:Fin 2→ℝ)(bs:B.transpose=B):
   (c30rTod5DegenerateStationaryPhysicalMatrix α r B w (c30rTod5DegenerateAngleSlots 0)).transpose=
     c30rTod5DegenerateStationaryPhysicalMatrix α r B w (c30rTod5DegenerateAngleSlots 0):=by
  have diag:(c30rTod5DegenerateStationaryDiagonal α r B).transpose=c30rTod5DegenerateStationaryDiagonal α r B:=by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact congrFun (congrFun bs (0:Fin 2)) (1:Fin 2) | exact congrFun (congrFun bs (1:Fin 2)) (0:Fin 2)
  simp only [c30rTod5DegenerateStationaryPhysicalMatrix,Matrix.transpose_mul,Matrix.transpose_transpose,diag,Matrix.mul_assoc]

theorem the_actual_charged_power_barrier_matrix_owns_its_metric_and_inverse_jets_on_the_whole_native_positive_ratio_room_and_uses_the_exact_physical_screen_area
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))
 (p0:∀y,P (orientedStationaryTime up 0) y=y)
 (horizon:C→(ℝ×(ℝ×ℝ)))(hm:ContMDiff PC 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ horizon)
 (i:C)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(z:E)(rp:0<axisRead 1 z)
 (live:chargedGaussianAngleProjection z∈Metric.ball (chartAt Ω i i) (A i).d):
 let e:=chartAt Ω i
 let y:=chargedGaussianAngleProjection z
 let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let Y:=fderiv ℝ (fun v:ℝ×Ω=>e (P (orientedStationaryTime up v.1) (e.symm v.2))) (0,y) (1,0)
 let v:=horizon (e.symm y)
 let L:=actualExtremeSharpCanonicalAngularWeight s (g Y Y) v.1 v.2.1 v.2.2
 let G:=L • c30rTod5NativeSharpEndScreen g Y ((1-s)/(1+s))
 let model:Cov2:=originalSharpExtremePhysicalLimit A Γ horizon P up i s
 MetricJetAt model z ∧ MetricJetAt (fun x=>(model x)⁻¹) z ∧ (model z).transpose=model z ∧
 (originalCountedBarrierScreenMatrix G).det=originalSharpAngularGramDet G:=by
 intro e y g Y v L G model
 let proj:=fun x:E=>(s,axisRead 1 x,chargedGaussianAngleProjection x)
 have gp0:ContDiff ℝ ∞ proj:=contDiff_const.prodMk ((axisRead 1).contDiff.prodMk ((axisRead 2).contDiff.prodMk (axisRead 3).contDiff))
 let J:=fun u:ℝ×(ℝ×Ω)=>originalSharpExtremePhysicalLimit A Γ horizon P up i u.1 (originalChargedNativePhaseVector (0,u.2.1,u.2.2))
 obtain ⟨cd,dn,_,mapJ⟩:=the_same_genuine_charged_gaussian_launch_gives_a_jointly_smooth_safe_Ernst_switch_matrix_at_every_physical_ratio_whose_four_dimensional_reader_is_independent_of_all_stationary_time A owns Γ gs gp pde P up ps p0 horizon hm i s (axisRead 1 z) y rp ss live
 have meq:model=J∘proj:=by funext x;exact mapJ s x
 have cm:ContDiffAt ℝ ∞ model z:=by rw [meq]; exact cd.comp z gp0.contDiffAt
 have md:MetricJetAt model z:=fun k l=>(contDiffAt_pi.mp (contDiffAt_pi.mp cm k) l).differentiableAt (by simp)
 have nz:(model z).det≠0:=by rw [meq];exact dn.ne
 have gi:MetricJetAt (fun x=>(model x)⁻¹) z:=nullArea_chartMetric_inverse_differentiableAt model md nz
 obtain ⟨sy,_,_⟩:=the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area (A i) (owns i).1 y live
 have symG (u v:Ω):G u v=G v u:=symmetry_of_the_canonical_comparison_bilinear g Y _ _ sy u v
 have mat:(originalCountedBarrierScreenMatrix G).transpose=originalCountedBarrierScreenMatrix G:=by
   ext k l;fin_cases k <;>fin_cases l <;>first | rfl | exact symG _ _
 have eqM:=the_same_genuine_charged_end_in_its_unchanged_receiving_chart_reads_exactly_its_canonical_curvature_barrier_model_at_every_time A Γ horizon P up i s z
 refine ⟨md,gi,?_,determinant_of_the_native_barrier_screen G symG⟩
 change Matrix.transpose (originalSharpExtremePhysicalLimit A Γ horizon P up i s z) = originalSharpExtremePhysicalLimit A Γ horizon P up i s z
 rw [eqM]
 exact symmetry_in_the_real_stationary_comparison_model _ _ _ _ mat
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_charged_power_barrier_matrix_owns_its_metric_and_inverse_jets_on_the_whole_native_positive_ratio_room_and_uses_the_exact_physical_screen_area
