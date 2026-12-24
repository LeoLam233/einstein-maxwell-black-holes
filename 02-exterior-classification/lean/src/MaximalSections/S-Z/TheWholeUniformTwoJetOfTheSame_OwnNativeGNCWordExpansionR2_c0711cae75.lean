import C30RTod5TheSameCompactExtremeReceivingWindowTurnsItsActualNativeLinearMetricWordErrorsIntoTheUniformFullTwoJetBudgetR2
import C30RSeatEndsTheTrueExtremeCorotatingEndHasAnAllTimeUniformLinearErrorWithAllNativeDerivativesOfItsPhysicalMetricAndFaradayFieldOnEveryFixedSpatialRatioAnnulusR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Code" => (Option (Sum Ix4 (Ix4×Ix4)))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]

def c30rTod5OriginalGNCWordOfPhysicalTwoCoordinateCode (a:Code):List Ix4:=
  match a with
  | none=>[]
  | some (Sum.inl i)=>[i]
  | some (Sum.inr (i,j))=>[j,i]

theorem c30rTod5_every_true_original_GNC_word_of_order_at_most_two_is_its_same_written_scalar_derivative
    (a:Code)(f:E→ℝ)(z:E):
    gncActualOrdinaryWord (c30rTod5OriginalGNCWordOfPhysicalTwoCoordinateCode a) f z =
      c30rTod5TruePhysicalCoordinateTwoWord a f z:=by
  rcases a with _|i
  · rfl
  rcases i with i|⟨i,j⟩ <;> rfl

/-- The actual raw extreme chart itself pays the full metric two-jet
on any true compact subroom. The true Euclidean basis is the one in
the original word expansion. Conformal, alpha, or time recharting
is not hidden in this estimate. -/
theorem c30rTod5_the_actual_four_metric_on_the_literal_extreme_spacetime_writer_owns_its_full_two_jet_from_the_same_GNC_annular_expansion
    (H:ClassificationInput (M:=M) (S:=S))
    (X:ℝ→E→M)(g₀:Cov2)(U K:Set E)(Uo:IsOpen U)(Kc:IsCompact K)(KU:K⊆U)
    (η:ℝ)(ηp:0<η)
    (sm:∀ε∈Ioo (0:ℝ) η,ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) U ∧ MapsTo (X ε) U H.outside)
    (g₀s:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g₀ z i j) U):
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
    (∀i j:Ix4,∀I:List Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
      |gncActualOrdinaryWord I (fun w=>G ε w i j) z-gncActualOrdinaryWord I (fun w=>g₀ w i j) z|≤C*ε)→
    (∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) U) ∧
    ∃B≥0,∀ε∈Ioo (0:ℝ) (min η 1),∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K,
      ‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤B:=by
  intro G words
  have gs:∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) U:=by
    intro ε ep i j
    exact rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (X ε) H.g H.g_smooth U Uo (sm ε ep).1 i j
  refine ⟨gs,c30rTod5_true_linear_metric_coordinate_word_errors_supply_one_uniform_frechet_two_jet_on_the_same_original_compact_room
    G g₀ U K Uo Kc KU η ηp g₀s gs ?_⟩
  intro i j code
  obtain ⟨C,C0,b⟩:=words i j (c30rTod5OriginalGNCWordOfPhysicalTwoCoordinateCode code)
  exact ⟨C,C0,fun ε ep z zk=>by
    simpa only [c30rTod5_every_true_original_GNC_word_of_order_at_most_two_is_its_same_written_scalar_derivative] using b ε ep z zk⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_true_original_GNC_word_of_order_at_most_two_is_its_same_written_scalar_derivative
#print axioms EMClassification.Tod4.c30rTod5_the_actual_four_metric_on_the_literal_extreme_spacetime_writer_owns_its_full_two_jet_from_the_same_GNC_annular_expansion
