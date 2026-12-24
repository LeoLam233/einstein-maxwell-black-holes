import C30RSeatEndsOneTrueOriginalSpacetimeRoomWithUniformMetricFaradayAndFirstStationaryJetsHasTheRealCorrectedKomarAndMagneticBoundsOnAllFourAxesAtEveryGenuineInteriorPointR2
import C30RSeatEndsTheThreeLiteralADMErnstPotentialsOfTheSameRotatingExtremeBlackHoleEndConvergeInAllTrueSpacetimeJetsOnTheWholeInfiniteTimeLineOfEveryFixedPhysicalRatioAnnulus
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


theorem the_unrotated_physical_metric_Faraday_Hodge_and_both_marked_corrected_Komar_fields_have_one_four_axis_budget_from_the_same_original_writer_in_the_literal_ADM_normalization
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (B ν:ℝ)(B₁:1≤B)(ν₀:0<ν):
 let α:=adm.a⁻¹
 let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr adm.a0)
 let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr adm.a0) H.R
 let o:=knActualOrientationOnIdenticalOriginalRegion reg adm.orientation
 let a:=fun m=>α*adm.electric m
 let b:=fun m=>α*adm.magnetic m
 ∃L≥0,∀(X:E→M)(O:Set E),IsOpen O→ContMDiffOn STModel STModel ∞ X O→MapsTo X O H.outside→
 ∀(V:E→E),ContDiffOn ℝ ∞ V O→(∀z∈O,mfderiv STModel STModel X z (V z)=H.T (X z))→∀z∈O,
 let G:=restMassActualNativeSpacetimeTensorPull X H.g
 let F:=restMassActualNativeSpacetimeTensorPull X H.F
 (∀i j k,|G z i j|≤B ∧ |F z i j|≤B ∧ |V z i|≤B ∧ |chartPartial (fun q=>G q i j) z k|≤B ∧ |chartPartial (fun q=>V q i) z k|≤B)→
 |a (X z)|≤B→ |b (X z)|≤B→(G z).det≤ -ν→
 ∀i j,|G z i j|≤L ∧ |F z i j|≤L ∧
 |restMassActualNativeSpacetimeTensorPull X (actualOrientedDual adm.orientation H.g H.F) z i j|≤L ∧
 |restMassActualNativeSpacetimeTensorPull X (knActualPhysicalCorrectedRealTwo H' o a b) z i j|≤L ∧
 |restMassActualNativeSpacetimeTensorPull X (actualCorrectedTwistTwo H' o a b) z i j|≤L:=by
 intro α H' reg o a b
 let C:=max B (|α| * B)
 have BC:B≤C:=le_max_left _ _
 have aB:|α| * B≤C:=le_max_right _ _
 obtain ⟨L,Lp,actual⟩:=the_same_genuine_spacetime_writer_and_its_original_metric_Faraday_and_stationary_one_jets_bound_the_actual_pulled_electromagnetic_and_corrected_Komar_tensors_on_all_four_original_coordinate_axes H' o a b C ν (B₁.trans BC) ν₀
 refine ⟨L,Lp,?_⟩
 intro X O oo xs inside V vs vel z hz G F pay ap bp det
 let V':=fun q=>α • V q
 have live:MapsTo X O H'.outside:=by rw [reg];exact inside
 have vs':ContDiffOn ℝ ∞ V' O:=by
   change ContDiffOn ℝ ∞ (fun q:E=>α • V q) O
   exact (contDiffOn_const (c:=α) : ContDiffOn ℝ ∞ (fun _:E=>α) O).smul vs
 have move:∀w∈O,mfderiv STModel STModel X w (V' w)=H'.T (X w):=by
   intro w hw
   change mfderiv STModel STModel X w (α • V w)=α • H.T (X w)
   exact ((mfderiv STModel STModel X w).map_smul α (V w)).trans (congrArg (fun b:TVec (X w)=>α • b) (vel w hw))
 have coeff(i:Ix4):(fun q=>V' q i)=fun q=>α*V q i:=rfl
 have sd(i:Ix4):DifferentiableAt ℝ (fun q=>V q i) z:=(axisRead i).differentiableAt.comp z ((vs.contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp))
 have cder(i k:Ix4):chartPartial (fun q=>V' q i) z k=α*chartPartial (fun q=>V q i) z k:=by
   rw [coeff,chartPartial,chartPartial]
   have h:=((sd i).hasFDerivAt.const_smul α).fderiv
   change (fderiv ℝ (α • (fun q=>V q i)) z) (eAxis k)=_
   rw [h];rfl
 have bound {u:ℝ} (hu:|u|≤B):|α*u|≤C:=by rw [abs_mul];exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans aB
 have p:=actual X O oo xs live V' vs' move z hz
 apply p
 · intro i j
   exact ⟨(pay i j 0).1.trans BC,(pay i j 0).2.1.trans BC,bound (pay i j 0).2.2.1⟩
 · intro k i j
   exact ⟨(pay i j k).2.2.2.1.trans BC,by rw [cder];exact bound (pay i j k).2.2.2.2⟩
 · exact ap.trans BC
 · exact bp.trans BC
 · exact det
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_unrotated_physical_metric_Faraday_Hodge_and_both_marked_corrected_Komar_fields_have_one_four_axis_budget_from_the_same_original_writer_in_the_literal_ADM_normalization
