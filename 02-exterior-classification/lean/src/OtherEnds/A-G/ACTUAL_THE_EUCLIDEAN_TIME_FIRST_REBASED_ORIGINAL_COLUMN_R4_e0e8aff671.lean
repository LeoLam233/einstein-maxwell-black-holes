import TOD6_OTHER_END_ACTUAL_THE_TRUE_TIME_FIRST_EUCLIDEAN_SCREEN_TERMINAL_COORDINATES_AND_THE_ORIGINAL_HEIGHT_FIRST_PRODUCT_TUBE_ARE_IDENTIFIED_WITH_BOTH_NORM_PRICES_AND_THE_EXACT_TWO_COMPONENT_ENERGY_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem original_terminal_rebase_of_a_genuine_native_tube_preserves_its_actual_intrinsic_manifold_jet_on_every_terminal_direction
    (F:OriginalGeneratorTubeParameters→M) (q:RealAffineTerminalTubeParameters)
    (hd:MDifferentiableAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F (originalEuclideanTimeFirstTubeRebase q)):
    let A:=originalEuclideanTimeFirstTubeRebase
    ∀ v:RealAffineTerminalTubeParameters,
      (show SpaceTimeModel from mfderiv 𝓘(ℝ,RealAffineTerminalTubeParameters) STModel (F ∘ A) q v)=
      mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F (A q) (A v):=by
  let A:=originalEuclideanTimeFirstTubeRebase
  have ha:MDifferentiableAt 𝓘(ℝ,RealAffineTerminalTubeParameters) 𝓘(ℝ,OriginalGeneratorTubeParameters) A q:=
    mdifferentiableAt_iff_differentiableAt.mpr A.toContinuousLinearMap.differentiableAt
  change ∀ v:RealAffineTerminalTubeParameters, (mfderiv 𝓘(ℝ,RealAffineTerminalTubeParameters) STModel (F ∘ A) q) v=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F (A q) (A v)
  intro v
  have hA:fderiv ℝ (fun u:RealAffineTerminalTubeParameters=>A u) q=A.toContinuousLinearMap:=A.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [mfderiv_comp q hd ha,mfderiv_eq_fderiv,hA]
  rfl
end
end EMClassification
#print axioms EMClassification.original_terminal_rebase_of_a_genuine_native_tube_preserves_its_actual_intrinsic_manifold_jet_on_every_terminal_direction
