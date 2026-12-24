import _native_ldh_flux_15.C30RSeatFluxParityOverlap
import _native_ldh_flux_15.C30RSeatFluxSelectedMetric
import _native_ldh_flux_15.C30RSeatFluxPhysicalSurface

/-! The selected section and outgoing optical graph are now the *same*
native metric. No free ADM metric, current, scalar registration or
moving rotation appears in the scalar comparison input. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


theorem the_true_optical_graph_gives_all_ADM_scalar_flux_inputs_in_either_orientation_of_the_measured_frame
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {R₀:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ) (y:SpaceModel) (hy:y∈k.target)
    (s:ActualPairSlot) (K:M3) (Ef X db:V3) (b A:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=k.symm y
    let e:=C.chart q
    let h:=C.metric q (e q)
    let g:=originalSelectedHarmonicMetric C k
    let J:=originalSelectedHarmonicJacobian C k y
    let Q:=(originalSelectedHarmonicTriad C k y).transpose
    let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
    let F₀:=fun z=>phase*D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ z)
    let L:=fun z=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) 0 0 / Complex.normSq (actualWeakErnstU E₀ z))
    let γ:=fun z=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z)
    ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q s K Ef X db b →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target → (∀i j,h i j=h j i) → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    ActualGraphOnMeasuredOpticalMetric (γ y) (g y) (L y) s.n (Q *ᵥ X) A ‖D.sameADMMass⁻¹ • y‖ →
    (∀i j,g y i j=g y j i) ∧ (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g y) v) ∧
      OriginalOpticalScalarRimAt γ g E₀ F₀ L (changePairedFrame Q s) (Q *ᵥ Ef) (signedComparisonShift Q X) y A D.sameADMMass ∧ b= -(actualWeakErnstP E₀ y).im ∧ Q.transpose*Q=1 ∧
      ∀n:V3,∀u v w:ℝ,dot3 (Q *ᵥ n) (testCurrent (changePairedFrame Q s) (Q *ᵥ Ef) (signedComparisonShift Q X) u v w)=
        dot3 n (testCurrent s Ef X u v w) :=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e h g J Q phase ψ E₀ F₀ L γ book ec ei hs hp raw
  have nj:=the_actual_selected_metric_mark_has_nonsingular_jacobian_without_any_orientation_input H D mark C y hy ec ei
  have sym: (∀i j,g y i j=g y j i) ∧ (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g y) v):=
    true_positive_spatial_gram_pulls_across_each_actual_nonsingular_chart h J hs hp nj
  have dt:=the_two_actual_smooth_orbit_marks_give_their_true_cartesian_transition_derivative H D mark C y hy ec
  obtain ⟨R,ort,rot,legs,sp,sa,sj,sb,rows,current⟩:=the_real_original_chamber_gives_its_four_harmonic_ADM_rows_without_choosing_an_orientation
    H D mark σ sec C θ y hy g s K Ef X db b book dt rfl hs hp sym.1 sym.2
  have co:actualSpinCoframe h*actualSpinFrame h=1:=(actual_spin_coframe_dual_exact h hs hp).1
  have equal:originalSelectedHarmonicTriad C k y=R:=by
    change actualSpinCoframe h*J*actualSpinFrame (g y)=R
    have price:J*actualSpinFrame (g y)=actualSpinFrame h*R:=legs
    rw [Matrix.mul_assoc,price,←Matrix.mul_assoc,co,Matrix.one_mul]
  have qr:Q=R.transpose:=congrArg Matrix.transpose equal
  have qo:Q.transpose*Q=1:=by rw [qr,Matrix.transpose_transpose];exact rot
  have admissible:ActualGraphOnMeasuredOpticalMetric (γ y) (g y) (L y) s.n (signedComparisonShift Q X) A ‖D.sameADMMass⁻¹ • y‖:=by
    obtain pos|neg:=each_true_orthogonal_triad_determinant_has_only_the_two_genuine_parities Q qo
    · simpa only [signedComparisonShift,pos,one_smul] using raw
    · simpa only [signedComparisonShift,neg,neg_one_smul] using reversing_the_comparison_covector_preserves_the_actual_optical_graph_and_rates _ _ _ _ _ _ _ raw
  refine ⟨sym.1,sym.2,⟨admissible,sp,sa,sj,?_⟩,sb,?_,?_⟩
  · rw [qr];exact rows
  · rw [qr,Matrix.transpose_transpose];exact rot
  · rw [qr];exact current

#print axioms the_true_optical_graph_gives_all_ADM_scalar_flux_inputs_in_either_orientation_of_the_measured_frame
end
end EMClassification.Tod3.C30RSeatFlux
