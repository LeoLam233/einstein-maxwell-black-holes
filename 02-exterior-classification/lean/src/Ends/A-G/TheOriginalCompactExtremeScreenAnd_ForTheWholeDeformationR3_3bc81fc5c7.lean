import C30RSeatEndsTheActualCompactPhysicalRangeOfTheFullErnstDeformationGivesAllAnnularJetErrorsWithoutRequiringItsNonlinearPositiveDenominatorDomainToBeConvexR2
import C30RSeatEndsTheOriginalFiniteMetricVelocityAndThreeErnstColumnsOfOneTrueHorizontalSpacetimeChartReproduceItsActualNonlinearSharpTensorAndNonsingularValueRangeR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]




local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)

/-- The physical strip s∈[0,1] and the nonnegative angular screen
enter only once. The same small range in the actual spacetime scaling then
works for every deformation parameter, every metric slot, and every word. -/
theorem one_uniform_small_physical_dilation_preserves_all_word_prices_of_the_same_sharp_metric_on_the_whole_closed_original_parameter_interval
 {P:Type*}(S:Set E)(step:P→ℝ)(en:∀p,0≤step p)(O:P→Set E)(oo:∀p,IsOpen (O p))(live:∀p,S⊆O p)
 (f h:P→E→Book)(fs:∀p,ContDiffOn ℝ ∞ (f p) (O p))(hs:∀p,ContDiffOn ℝ ∞ (h p) (O p))
 (ctrl:OriginalSharpAnnularJetControl S step f h)
 (parameter:∀p,∀z∈S,f p z none∈Icc (0:ℝ) 1 ∧ h p z none∈Icc (0:ℝ) 1)
 (screen:∀p,∀z∈S,originalSharpSpacetimeBookStationaryNorm (h p z)≤0):
 ∃δ>0,∀i j:Ix4,∀I:List Ix4,∃C≥0,∀p,step p<δ→∀z∈S,
 |gncActualOrdinaryWord I (fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight i j (f p w))) z-
  gncActualOrdinaryWord I (fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight i j (h p w))) z|≤C*step p:=by
 classical
 obtain ⟨B,bp,_,_,bound⟩:=ctrl []
 let ball:=Metric.closedBall (0:Book) B
 have fb:∀p,MapsTo (f p) S ball:=fun p z hz=>by simpa only [ball,Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet] using (bound p z hz).1
 have hb:∀p,MapsTo (h p) S ball:=fun p z hz=>by simpa only [ball,Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet] using (bound p z hz).2.1
 have poly:ContDiff ℝ ∞ originalSharpSpacetimeBookStationaryNorm:=(the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots 0 0).1
 obtain ⟨C,cp,cb⟩:=all_actual_four_dimensional_words_of_a_smooth_nonlinear_parameterized_end_deformation_preserve_the_linear_physical_annulus_error S step en O oo live [] (univ:Set Book) ball isOpen_univ (isCompact_closedBall _ _) (convex_closedBall _ _) (subset_univ _) _ poly.contDiffOn f h fs hs (fun _ _ _=>mem_univ _) (fun _ _ _=>mem_univ _) fb hb ctrl
 let δ:ℝ:=1/(2*(C+1))
 have den:0<2*(C+1):=by linarith
 have δp:0<δ:=div_pos zero_lt_one den
 let P':= {p:P // step p<δ}
 let real:=fun p:P'=>step p.val
 let K:=ball∩{p:Book|p none∈Icc (0:ℝ) 1 ∧ originalSharpSpacetimeBookStationaryNorm p≤1/2}
 have kc:IsCompact K:=(isCompact_closedBall _ _).inter_right ((isClosed_Icc.preimage (continuous_apply none)).inter (isClosed_le poly.continuous continuous_const))
 have hold:∀p:P',MapsTo (h p.val) S K:=fun p z hz=>⟨hb _ hz,(parameter _ z hz).2,(screen _ z hz).trans (by norm_num)⟩
 have actual:∀p:P',MapsTo (f p.val) S K:=by
  intro p z hz
  refine ⟨fb _ hz,(parameter _ z hz).1,?_⟩
  have near:|originalSharpSpacetimeBookStationaryNorm (f p.val z)-originalSharpSpacetimeBookStationaryNorm (h p.val z)|≤C*step p.val:=cb p.val z hz
  have low:0≤step p.val:=en _
  have w:=((lt_div_iff₀ den).mp p.property)
  nlinarith only [le_abs_self (originalSharpSpacetimeBookStationaryNorm (f p.val z)-originalSharpSpacetimeBookStationaryNorm (h p.val z)),near,screen p.val z hz,low,w]
 have ctrl':OriginalSharpAnnularJetControl S real (fun p:P'=>f p.val) (fun p:P'=>h p.val):=by
  intro I;obtain ⟨b,b0,l,l0,atp⟩:=ctrl I;exact ⟨b,b0,l,l0,fun p=>atp p.val⟩
 refine ⟨δ,δp,?_⟩
 intro i j I
 let read:=originalSharpSpacetimeBookEight i j
 let U:=read ⁻¹' actualSharpEightOpen
 have rs:ContDiff ℝ ∞ read:=(the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots i j).2
 obtain ⟨op,vs,good⟩:=actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room
 have uo:IsOpen U:=op.preimage rs.continuous
 have ku:K⊆U:=fun _ hq=>good _ hq.2.1 hq.2.2
 obtain ⟨l,lp,exactPrice⟩:=the_native_four_dimensional_end_jets_of_a_parameterized_deformation_only_need_its_compact_actual_value_range_inside_the_true_nonsingular_room
   S real (fun p=>en p.val) (fun p:P'=>O p.val) (fun p=>oo _) (fun p=>live _) U K uo kc ku
   (actualSharpEightValue ∘ read) (vs.comp rs.contDiffOn (fun _ h=>h)) _ _ (fun p=>fs p.val) (fun p=>hs p.val)
   actual hold ctrl' I
 exact ⟨l,lp,fun p hp z hz=>exactPrice ⟨p,hp⟩ z hz⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_uniform_small_physical_dilation_preserves_all_word_prices_of_the_same_sharp_metric_on_the_whole_closed_original_parameter_interval
