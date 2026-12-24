import C30RSeatEndsTheOriginalCompactExtremeScreenAndItsOwnBoundedNativeFieldBookKeepEveryRankOneHorizontalMetricJetInTheSameNonsingularErnstRangeForTheWholeDeformationR3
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

/-- The finite range is the physical compact range on the whole time line.
The derivatives here are genuine, not totalized fderiv values at points
where the sharp denominator might have vanished. -/
theorem the_genuine_raw_physical_and_limiting_Ernst_books_have_smooth_metric_slots_at_every_true_positive_annular_point_on_one_uniform_range_of_dilations
 {P:Type*}(S:Set E)(step:P→ℝ)(en:∀p,0≤step p)(O:P→Set E)(oo:∀p,IsOpen (O p))(live:∀p,S⊆O p)
 (f h:P→E→Book)(fs:∀p,ContDiffOn ℝ ∞ (f p) (O p))(hs:∀p,ContDiffOn ℝ ∞ (h p) (O p))
 (ctrl:OriginalSharpAnnularJetControl S step f h)
 (parameter:∀p,∀z∈S,f p z none∈Icc (0:ℝ) 1 ∧ h p z none∈Icc (0:ℝ) 1)
 (screen:∀p,∀z∈S,originalSharpSpacetimeBookStationaryNorm (h p z)≤0):
 ∃δ>0,∀p,step p<δ→∀z∈S,∀i j:Ix4,
 ContDiffAt ℝ ∞ (fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight i j (f p w))) z ∧
 ContDiffAt ℝ ∞ (fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight i j (h p w))) z:=by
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
 refine ⟨δ,δp,?_⟩
 intro p hp z hz i j
 let q:P':=⟨p,hp⟩
 let read:=originalSharpSpacetimeBookEight i j
 have rs:ContDiff ℝ ∞ read:=(the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots i j).2
 obtain ⟨op,vs,good⟩:=actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room
 have fg:read (f p z)∈actualSharpEightOpen:=good _ (actual q hz).2.1 (actual q hz).2.2
 have mg:read (h p z)∈actualSharpEightOpen:=good _ (hold q hz).2.1 (hold q hz).2.2
 have fd:ContDiffAt ℝ ∞ (f p) z:=(fs p).contDiffAt ((oo p).mem_nhds (live p hz))
 have hd:ContDiffAt ℝ ∞ (h p) z:=(hs p).contDiffAt ((oo p).mem_nhds (live p hz))
 have aF:ContDiffAt ℝ ∞ actualSharpEightValue (read (f p z)):=vs.contDiffAt (op.mem_nhds fg)
 have aH:ContDiffAt ℝ ∞ actualSharpEightValue (read (h p z)):=vs.contDiffAt (op.mem_nhds mg)
 have bF:ContDiffAt ℝ ∞ (read ∘ f p) z:=rs.contDiffAt.comp z fd
 have bH:ContDiffAt ℝ ∞ (read ∘ h p) z:=rs.contDiffAt.comp z hd
 change ContDiffAt ℝ ∞ (actualSharpEightValue ∘ (read ∘ f p)) z ∧ ContDiffAt ℝ ∞ (actualSharpEightValue ∘ (read ∘ h p)) z
 exact ⟨aF.comp z bF,aH.comp z bH⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_raw_physical_and_limiting_Ernst_books_have_smooth_metric_slots_at_every_true_positive_annular_point_on_one_uniform_range_of_dilations
