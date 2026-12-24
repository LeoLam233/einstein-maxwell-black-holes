import _native_ldh_flux_15.C30RSeatFluxActualFinalGraphNewtonAndTiltOnTheOneMarkedTail
import _native_ldh_flux_15.C30RSeatFluxTrueFinalOpticalMetricGivesNativeSeedJet
import _native_ldh_flux_15.C30RSeatFluxGenuineGrowingAmplitudeUniformOnEveryOriginalADMSphere

/-! A fixed genuine §7 graph pays the native conformal metric jet
needed to construct the actual growing test. Once that test's compact
correction is available, the same graph supplies the scalar comparison
on the full measured original ADM sphere, with or without reflection.
The first theorem does not consume any spinor, so using both is acyclic. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric MeasureTheory Matrix Tod4 RestHarmonic RestNewton
  SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology Manifold ContDiff Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

section TrueSeedJet
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Before selecting any spinor, the true final height already pays the
conformal metric jet at every genuinely cofinal ADM sample. -/
theorem the_same_final_height_and_its_true_flat_source_pay_the_marked_ADM_conformal_metric_and_first_jet_before_choosing_any_spinor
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
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf SPre RPre APre : ℝ) (Ap : 0 ≤ APre) (nPre : ℕ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q => (σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N := fun q => -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let q := fun y=>k.symm y
    let g := originalSelectedHarmonicMetric C k
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀ := fun y=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ y)
    let L := fun y=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y) 0 0/Complex.normSq (SwitchedFlux.actualWeakErnstU E₀ y))
    let u := fun y => (D.a⁻¹)⁻¹ * (D.product.symm (σ (k.symm y))).1 - vInf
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
    ContDiffOn ℝ ∞ u {x : SpaceModel | SPre<‖x‖} →
    RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀ y : SpaceModel,RPre<‖y‖ →
      |graphCoreLaplacian u y|≤APre*((1+Real.log ‖y‖)^nPre*‖y‖^(-(7/2):ℝ)) ∧
      ∀ i j : Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) y|≤
        APre*‖y‖^(-(5/2:ℝ)+1/24)) →
    ∃ A ≥ 0, ∀ {I : Type*} {l : Filter I} (x : I → SpaceModel),
      Tendsto (fun j=>‖x j‖) l atTop →
      (∀ᶠj in l,TrueHorizontalGraphWeakJetAt γ g L V A (x j)) ∧
      ∀ s : I → ℝ, (∀ᶠj in l,s j = Real.log ‖x j‖) →
        Tendsto (fun j u v=>nativeSpinConformalMetric g L (x j) u v) l (𝓝 actualSpinIdentitySlots) ∧
        ∃ B≥0,∀ᶠj in l,(L (x j))^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) (x j)≤
          B*Real.exp (-(1/3:ℝ)*s j) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ met N q g ψ E₀ L u γ V kc ki ss ce ci hs hp unit orth np nslot us uj src
  have mark := the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart H D k cofinal dom cut kc ki
  obtain ⟨_, Rv,Rv1,Bv,Bv0,h⟩ :=
    the_actual_final_maximal_heights_own_Newton_profile_pays_its_real_optical_covector_in_both_ADM_radius_units
      H D mp σ sec mark cut vInf SPre RPre APre Ap nPre ss us uj src
  have weak : ∃ Rv ≥ 1, ∃ Bv ≥ 0, ∀ z : SpaceModel, Rv < ‖z‖ →
      (∀ i : Ix3,DifferentiableAt ℝ (fun y=>V y i) z) ∧
      (∀ i : Ix3,|V z i|≤Bv*‖z‖^(-(2:ℝ)+1/24)) ∧
      ∀ i j : Ix3,|actualGraphAxisDerivative j (fun y=>V y i) z|≤Bv*‖z‖^(-(5/2:ℝ)+1/24) :=
    ⟨Rv,Rv1,Bv,Bv0,fun z hz=>⟨(h z hz).1,(h z hz).2.1,(h z hz).2.2.1⟩⟩
  exact actual_the_true_final_section_in_the_same_raw_ADM_mark_pays_its_native_conformal_matrix_and_weighted_Dirac_first_jet_from_only_its_weak_physical_slope_and_preliminary_derivative
    H D mp σ sec C θ S₀ K Ef X db b η book R₀ k dom cofinal cut kc ki ss ce ci hs hp unit orth np nslot weak

#print axioms the_same_final_height_and_its_true_flat_source_pay_the_marked_ADM_conformal_metric_and_first_jet_before_choosing_any_spinor
end TrueSeedJet

section SameCorrectedRim
variable {M I J P S : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [Fintype J] {A : ActualSpatialMetricAtlas M}
  [TopologicalSpace P] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel P] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ P] [IsManifold CutModel ∞ S]

/-- The same actual height pays the tilt input of the whole-sphere
scalar rim for any fixed compact correction of the physically
mass-normalized seed. The reflected amplitude is read on the same
spinor when there is a reflecting face. -/
theorem the_same_true_final_height_and_mass_normalized_corrected_spinor_pay_the_original_scalar_boundary_law_on_every_whole_ADM_sphere
    (H:ClassificationInput (M:=P) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (σ:(OrbitSpace H.flow H.outside)→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (a:(OrbitSpace H.flow H.outside)) (θ:ℝ)
    {t R:(OrbitSpace H.flow H.outside)→ℝ} {E Z:RestActualSpatialDivergenceField C} (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K:(OrbitSpace H.flow H.outside)→M3) (η:(p:P)→TVec p)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    {R₀:ℝ} (k₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (view:C.chart a=k₀ ∨ C.chart a=knActualReflectedPhysicalOrbitChart k₀)
    (target:k₀.target={y|R₀<‖y‖}) (cofinal:D.productRadius≤R₀)
    (cut:∀y∈k₀.target,(D.product (0,k₀.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    {base : Filter I} (r : I → ℝ) (rFar : Tendsto r base atTop)
    (endH : ActualSpinEndHeightCover M J) (i : J)
    (inc : (OrbitSpace H.flow H.outside) → M) (ic : Continuous inc) (Rfar : ℝ)
    (cof : ∀ y : SpaceModel, Rfar ≤ ‖y‖ → y ∈ k₀.target ∧
      inc (k₀.symm y) ∈ endH.tail i ∧ endH.depth i (inc (k₀.symm y)) = Real.log ‖y‖)
    (F : ActualC30RMarkedSpinLift A) (ψ₀ η₀ : ∀ x, F.PhysicalFiber x)
    (Ψ : F.SmoothSection (F.sectionAdd ψ₀ η₀))
    (K₀ : Set M) (Kc : IsCompact K₀) (ηK : F.sectionSupport η₀ ⊆ K₀) (n : ℕ)
    (reflect : Option (M → M))
    (realCopy : ∀ ρ, reflect = some ρ → Continuous ρ ∧ ∃ U : Set M,
      endH.tail i ⊆ U ∧ (∀ x ∈ U, ρ x ∉ U) ∧ (∀ x ∈ U, endH.height (ρ x) = endH.height x) ∧
      F.sectionSupport ψ₀ ⊆ U)
    (vInf SPre RPre APre : ℝ) (Ap : 0≤APre) (nPre : ℕ) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let k:=k₀
    let f:=base ×ˢ (⊤:Filter GraphUnitSphere)
    let y:=fun j:I×GraphUnitSphere=>r j.1 • j.2.val
    let q:=fun j=>k.symm (y j)
    let g:=originalSelectedHarmonicMetric C k
    let Q₁:=fun j=>(originalSelectedHarmonicTriad C k (y j)).transpose
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
    let L:=fun z=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (SwitchedFlux.actualWeakErnstU E₀ z))
    let spin := F.markedPhysicalSpinRegularizer (actualOriginalGrowingTau endH n) (F.sectionAdd ψ₀ η₀)
    let v := fun j : I × GraphUnitSphere => spin (inc (q j))
    let w := match reflect with
      | none => (fun _ : I × GraphUnitSphere => (0 : ℝ))
      | some ρ => (fun j => spin (ρ (inc (q j))))
    let V:=fun z=> (-(L z)⁻¹) • (fun i:Ix3=>met (κ (k.symm z)) (D.a⁻¹ • H.T (κ (k.symm z)))
      (mfderiv NativeSpaceModel STModel (κ∘k.symm) z (endUnitAxis i)))
    let c:=D.sameADMMass
    let u := fun y => (D.a⁻¹)⁻¹ * (D.product.symm (σ (k.symm y))).1 - vInf
    let ν:=fun j:I×GraphUnitSphere=>actualC30RLiteralOriginalSphereGaussNormal C k (r j.1) j.2
    let frame:=fun j:I×GraphUnitSphere=>actualC30RWholeCoordinateSphereFrame j.2
    let area:=fun j=>‖y j‖^2*restMassNativeSphereTangentGramArea (g (y j)) (frame j)
    let d:=fun j=>dot3 (Q₁ j *ᵥ ν j) (actualNativeFrameD g L (y j))
    let err:=fun j=>dot3 (ν j) (testCurrent (G.S (q j)) (G.fE (q j)) (G.X (q j)) (G.b (q j)) (v j) (w j))-
      2*(c*d j)
    let m:Measure GraphUnitSphere:=(volume : Measure SpaceModel).toSphere
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric p z) x) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀u:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p u)=0) →
    (∀p,0<N p) → (∀p,(G.S p).n=N p) →
    restActualSpatialWrittenSmooth C t →
    ContDiffOn ℝ ∞ u {x : SpaceModel | SPre<‖x‖} →
    RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀ y : SpaceModel,RPre<‖y‖ →
      |graphCoreLaplacian u y|≤APre*((1+Real.log ‖y‖)^nPre*‖y‖^(-(7/2):ℝ)) ∧
      ∀ i j : Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) y|≤
        APre*‖y‖^(-(5/2:ℝ)+1/24)) →
    (∀ z : SpaceModel, Rfar ≤ ‖z‖ → F.squaredNorm (ψ₀ (inc (k.symm z))) = (c * L z) ^ 2) →
    (∀ᶠj in f,(G.S (q j)).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
      Tendsto err f (𝓝 0) ∧ Tendsto area f (𝓝 (D.sameADMMass^2)) ∧
      (∀ᶠi in base,Integrable (fun angle=>area (i,angle)*err (i,angle)) m) ∧
      Tendsto (fun i=>∫ angle,area (i,angle)*err (i,angle) ∂m) base (𝓝 0) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ met N k f y q g Q₁ ψ E₀ L spin v w V c u ν frame area d err m
    kc ki ss ce ci hs hp unit orth npos nslot ts us uj src seed
  have mark := the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart H D k cofinal target cut kc ki
  obtain ⟨_,Rv,_R1,Bv,_B0,h⟩ :=
    the_actual_final_maximal_heights_own_Newton_profile_pays_its_real_optical_covector_in_both_ADM_radius_units
      H D mp σ sec mark cut vInf SPre RPre APre Ap nPre ss us uj src
  have far:Tendsto (fun j=>‖y j‖) f atTop:=
    the_actual_radii_of_the_whole_original_coordinate_spheres_escape_uniformly_in_all_physical_sphere_labels r rFar
  have slope : ∀ᶠj in f,∀i,|V (y j) i|≤Bv*‖D.sameADMMass⁻¹ • y j‖^(-(2:ℝ)+1/24):=
    (far.eventually_gt_atTop Rv).mono (fun j hj=>(h (y j) hj).2.2.2)
  exact actual_original_final_section_and_the_same_growing_spinor_before_any_compact_limit_pay_the_complete_integrated_outgoing_law_in_both_the_one_sided_and_the_folded_case
    H D mp σ sec C a θ G K η book k₀ view target cofinal cut r rFar Bv c mp endH i inc ic Rfar cof F
    ψ₀ η₀ Ψ K₀ Kc ηK n reflect realCopy kc ki ss ce ci hs hp unit orth npos nslot ts slope seed

#print axioms the_same_true_final_height_and_mass_normalized_corrected_spinor_pay_the_original_scalar_boundary_law_on_every_whole_ADM_sphere
end SameCorrectedRim
end
end EMClassification.Tod3.C30RSeatFlux
