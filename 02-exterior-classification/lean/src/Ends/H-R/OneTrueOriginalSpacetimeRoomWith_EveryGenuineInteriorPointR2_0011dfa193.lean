import C30RSeatEndsOneUniformLorentzDeterminantMarginAndTheMeasuredOriginalRowsControlBothPhysicalHodgeDualsAndAllOfTheLiteralCorrectedKillingTensorWithoutAnyLapseDenominatorR3
import C30RSeatEndsTheActualAntisymmetricStationaryMetricDerivativeOnEveryPositivePhysicalExtremeAnnulusIsAPolynomialOfTheFirstNativeJetsOfItsOwnMetricAndVelocityWithAnExplicitUniformBoundR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


/-- Measured zeroth/first entries and the determinant margin need only
hold at the receiving point. Orientation itself is reconstructed there
from its genuine open spacetime writer; it is not an input. -/
theorem the_same_genuine_spacetime_writer_and_its_original_metric_Faraday_and_stationary_one_jets_bound_the_actual_pulled_electromagnetic_and_corrected_Komar_tensors_on_all_four_original_coordinate_axes
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(a b:M→ℝ)
 (B ν:ℝ)(B₁:1≤B)(ν₀:0<ν):
 ∃L≥0,∀(X:E→M)(O:Set E),IsOpen O→ContMDiffOn STModel STModel ∞ X O→MapsTo X O H.outside→
  ∀(V:E→E),ContDiffOn ℝ ∞ V O→(∀z∈O,mfderiv STModel STModel X z (V z)=H.T (X z))→
  ∀x∈O,
  let G:=restMassActualNativeSpacetimeTensorPull X H.g
  let F:=restMassActualNativeSpacetimeTensorPull X H.F
  (∀i j,|G x i j|≤B ∧ |F x i j|≤B ∧ |V x i|≤B)→
  (∀k i j,|chartPartial (fun z=>G z i j) x k|≤B ∧ |chartPartial (fun z=>V z i) x k|≤B)→
  |a (X x)|≤B→|b (X x)|≤B→(G x).det≤ -ν→
  ∀i j,|G x i j|≤L ∧ |F x i j|≤L ∧
   |restMassActualNativeSpacetimeTensorPull X (actualOrientedDual o H.g H.F) x i j|≤L ∧
   |restMassActualNativeSpacetimeTensorPull X (knActualPhysicalCorrectedRealTwo H o a b) x i j|≤L ∧
   |restMassActualNativeSpacetimeTensorPull X (actualCorrectedTwistTwo H o a b) x i j|≤L:=by
 let m:=B+16*B^2
 have B₀:0≤B:=zero_le_one.trans B₁
 have Bm:B≤m:=le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
 obtain ⟨C,cp,answers⟩:=uniform_material_four_metric_and_Komar_entries_with_a_genuine_negative_determinant_margin_bound_both_true_Maxwell_corrected_Killing_reads_for_either_orientation m ν (B₁.trans Bm) ν₀
 refine ⟨max B C,B₀.trans (le_max_left _ _),?_⟩
 intro X O ho js live V vs vel x hx G F values jets ha hb hd
 let K:=writtenKillingTwo G V
 have sg(i j:Ix4):ContDiffAt ℝ ∞ (fun z=>G z i j) x:=(rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor X H.g H.g_smooth O ho js i j).contDiffAt (ho.mem_nhds hx)
 have sv(i:Ix4):DifferentiableAt ℝ (fun z=>V z i) x:=by
   exact ((axisRead i).differentiableAt.comp x ((vs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)))
 have ck:=an_actual_uniform_bound_on_the_same_metric_and_velocity_one_jets_pays_each_unmodified_Komar_entry_without_an_inverse_metric G V x B B₀ (fun i j=>(sg i j).differentiableAt (by simp)) sv (fun i j=>⟨(values i j).1,(values i j).2.2⟩) jets
 have cont:ContinuousAt G x:=continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>(sg i j).continuousAt))
 have ng:(G x).det<0:=hd.trans_lt (neg_lt_zero.mpr ν₀)
 have neg:∀ᶠz in 𝓝 x,(G z).det<0:=((continuous_id.matrix_det.continuousAt.comp cont).tendsto).eventually (Iio_mem_nhds ng)
 have joint:O∩{z:E|(G z).det<0}∈𝓝 x:=inter_mem (ho.mem_nhds hx) neg
 obtain ⟨ρ,rp,small⟩:=Metric.mem_nhds_iff.mp joint
 let U:=Metric.ball x ρ
 have sub:U⊆O:=fun z hz=>(small hz).1
 have ux:x∈U:=Metric.mem_ball_self rp
 obtain ⟨σ,sign,_,Jr,_,Kr,Ki⟩:=the_same_genuine_material_room_reads_both_components_of_the_original_Maxwell_corrected_Komar_tensor_on_every_pair_using_one_physical_Hodge_sign H o a b X U Metric.isOpen_ball (convex_ball x ρ).isPreconnected x ux (js.mono sub) (fun _ hz=>live (sub hz)) V (vs.mono sub) (fun z hz=>vel z (sub hz)) (fun z hz=>(small hz).2)
 have Kb:16*B^2≤m:=le_add_of_nonneg_left B₀
 have ans:=answers (G x) (F x) (K x) (a (X x)) (b (X x)) σ sign
   (fun i j=>⟨(values i j).1.trans Bm,(values i j).2.1.trans Bm,(ck i j).trans Kb⟩)
   (ha.trans Bm) (hb.trans Bm) hd
 have jf:restMassActualNativeSpacetimeTensorPull X (actualOrientedDual o H.g H.F) x=physicalPointDual (G x) (F x) σ:=(Jr ux).symm.trans (writtenFixedHodge_eq_physical G F σ x)
 intro i j
 refine ⟨(values i j).1.trans (le_max_left _ _),(values i j).2.1.trans (le_max_left _ _),?_,?_,?_⟩
 · rw [jf];exact (ans i j).1.trans (le_max_right _ _)
 · rw [←Kr ux]
   change |K x i j-2*(a (X x)*F x i j+b (X x)*writtenFixedHodge G F σ x i j)|≤max B C
   rw [writtenFixedHodge_eq_physical];exact (ans i j).2.2.1.trans (le_max_right _ _)
 · rw [←Ki ux]
   change |writtenFixedHodge G K σ x i j-2*(a (X x)*writtenFixedHodge G F σ x i j-b (X x)*F x i j)|≤max B C
   rw [writtenFixedHodge_eq_physical,writtenFixedHodge_eq_physical];exact (ans i j).2.2.2.trans (le_max_right _ _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_spacetime_writer_and_its_original_metric_Faraday_and_stationary_one_jets_bound_the_actual_pulled_electromagnetic_and_corrected_Komar_tensors_on_all_four_original_coordinate_axes
