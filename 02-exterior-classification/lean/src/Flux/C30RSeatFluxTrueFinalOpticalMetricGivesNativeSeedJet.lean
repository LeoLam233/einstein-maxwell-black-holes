import _native_ldh_flux_15.C30RSeatFluxOriginalHarmonicGraphFromOneGaussBook
import _native_ldh_flux_15.C30RSeatFluxOriginalOuterLapseSmooth
import C30RSeatSpin.OriginalGraphDiracMetric

/-! The same physical final section from §7 and its old ADM end
supply the exact conformal Gram, its approximation and the
required native first-jet Dirac price. No second section, metric,
height or strong improved Hessian is introduced. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinEnd SpinClifford PairedGeometry ChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_the_true_final_section_in_the_same_raw_ADM_mark_pays_its_native_conformal_matrix_and_weighted_Dirac_first_jet_from_only_its_weak_physical_slope_and_preliminary_derivative
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0 < D.sameADMMass)
    (σ : OrbitSpace H.flow H.outside → H.actualOutsideOpen) (sec : ∀ q,H.actualOrbitProjection (σ q)=q)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ : ℝ)
    (S₀ : OrbitSpace H.flow H.outside → ActualPairSlot) (K : OrbitSpace H.flow H.outside → M3)
    (Ef X db : OrbitSpace H.flow H.outside → V3) (b : OrbitSpace H.flow H.outside → ℝ)
    (η : (x : M)→TVec x)
    (book : ∀ q, ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q))
    (R₀ : ℝ) (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (dom : k.target={y|R₀<‖y‖}) (cofinal : D.productRadius≤R₀)
    (cut : ∀ y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q => (σ q).val
    let met := Recovery.knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N := fun q => -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let q := fun y=>k.symm y
    let g := originalSelectedHarmonicMetric C k
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀ := fun y=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ y)
    let L := fun y=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y) 0 0/Complex.normSq (SwitchedFlux.actualWeakErnstU E₀ y))
    let γ := fun y=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
    let V := fun y=> (-(L y)⁻¹) • (fun i:Ix3=>met (κ (q y)) (D.a⁻¹ • H.T (κ (q y)))
      (mfderiv NativeSpaceModel STModel (κ∘k.symm) y (endUnitAxis i)))
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀p, ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p, ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric p z) x) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀u:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p u)=0) →
    (∀p,0<N p) → (∀p,(S₀ p).n=N p) →
    (∃ Rv ≥ 1,∃ Bv ≥ 0,∀ z : SpaceModel, Rv < ‖z‖ →
      (∀i:Ix3, DifferentiableAt ℝ (fun y=>V y i) z) ∧
      (∀i:Ix3, |V z i|≤Bv*‖z‖^(-(2:ℝ)+1/24)) ∧
      ∀i j:Ix3, |actualGraphAxisDerivative j (fun y=>V y i) z|≤Bv*‖z‖^(-(5/2:ℝ)+1/24)) →
    ∃ A ≥ 0, ∀ {I : Type*} {l : Filter I} (x : I → SpaceModel),
      Tendsto (fun j=>‖x j‖) l atTop →
      (∀ᶠj in l,TrueHorizontalGraphWeakJetAt γ g L V A (x j)) ∧
      ∀ s : I → ℝ, (∀ᶠj in l,s j = Real.log ‖x j‖) →
        Tendsto (fun j u v=>nativeSpinConformalMetric g L (x j) u v) l (𝓝 actualSpinIdentitySlots) ∧
        ∃ B≥0,∀ᶠj in l,(L (x j))^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) (x j)≤
          B*Real.exp (-(1/3:ℝ)*s j) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ met N q g ψ E₀ L γ V kc ki ss ce ci hs hp unit orth np nslot weak
  obtain ⟨Rv,Rvp,Bv,Bv0,vjet⟩ := weak
  let Rold := max D.cutRadius D.productRadius
  let R := max R₀ (max Rold Rv)
  let O := {y:SpaceModel|R<‖y‖}
  have oo : IsOpen O := isOpen_lt continuous_const continuous_norm
  have vR : Rv≤R := (le_max_right _ _).trans (le_max_right _ _)
  have Rt : Rold≤R := (le_max_left _ _).trans (le_max_right _ _)
  have mark := the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart H D k cofinal dom cut kc ki
  have lp : ∀ y∈k.target,0<L y :=
    (the_same_original_ADM_mark_and_Gauss_chambers_give_smooth_positive_optical_height_on_the_entire_actual_tail
      H D σ sec C θ S₀ K Ef X db b book mark cofinal ce).2
  have same (z:SpaceModel) (oz:z∈O) (i j:Ix3) :
      (L z)^2*g z i j=γ z i j-(L z)^2*V z i*V z j := by
    have zy : R < ‖z‖ := oz
    have zt : z∈k.target := by rw [dom]; exact (le_max_left _ _).trans_lt zy
    let p := q z
    have hp' := (C.chart p).map_source (C.memSource p)
    exact (the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
      H D σ sec C θ mark cut Rold (le_max_left _ _) (le_max_right _ _) z zt (Rt.trans_lt zy)
      (S₀ p) (K p) (Ef p) (X p) (db p) (b p) Bv η (book p)
      ss (ce p) (ci p) unit orth np (nslot p) (hs p _ hp') (hp p _ hp') (lp z zt)).1 i j
  refine ⟨Bv,Bv0,fun {I} {l} x far => ?_⟩
  have graph : ∀ᶠ j in l,TrueHorizontalGraphWeakJetAt γ g L V Bv (x j) := by
    filter_upwards [far.eventually_gt_atTop R] with j hj
    have oz:x j∈O:=hj
    obtain ⟨vD,vval,vder⟩:=vjet (x j) (vR.trans_lt hj)
    refine ⟨fun i k=>(oo.eventually_mem oz).mono (fun z hz=>same z hz i k),vD,vval,?_⟩
    exact vder
  refine ⟨graph,fun s clock => ?_⟩
  exact the_measured_H_with_its_actual_weak_horizontal_graph_produces_the_whole_integrable_Dirac_metric_jet
    H τ D mp x far g V Bv Bv0 s clock graph

#print axioms actual_the_true_final_section_in_the_same_raw_ADM_mark_pays_its_native_conformal_matrix_and_weighted_Dirac_first_jet_from_only_its_weak_physical_slope_and_preliminary_derivative
end
end EMClassification.Tod3.C30RSeatFlux
