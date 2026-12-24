import _native_ldh_flux_15.C30RSeatFluxLiteralHarmonicObserverEitherHodgeHand
import _native_ldh_flux_15.C30RSeatFluxOutgoingFromTheActualFinalGraphSlope
import _native_ldh_flux_15.C30RSeatFluxOriginalOuterLapseSmooth
import _native_ldh_flux_15.C30RSeatFluxOriginalGrowingAmplitudeChangesNoPhysicalField

/-! The integrated outgoing law on the actual full original coordinate
spheres, with their own measure and true normals. The fixed physical
section book and its genuine slope and test amplitudes are supplied once;
neither an auxiliary optical graph nor a frame-measurability axiom enters. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric MeasureTheory Matrix Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry Recovery ChartCovariance SwitchedFlux EMClassification.PairedFlux
open scoped Topology Manifold ContDiff Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_original_final_section_pays_the_entire_scalar_flux_comparison_on_its_actual_complete_ADM_spheres_with_their_true_measure_and_normals
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (σ:(OrbitSpace H.flow H.outside)→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (a:(OrbitSpace H.flow H.outside)) (θ:ℝ)
    {t R:(OrbitSpace H.flow H.outside)→ℝ} {E Z:RestActualSpatialDivergenceField C} (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K:(OrbitSpace H.flow H.outside)→M3) (η:(p:M)→TVec p)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    {R₀:ℝ} (k₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (view:C.chart a=k₀ ∨ C.chart a=knActualReflectedPhysicalOrbitChart k₀)
    (target:k₀.target={y|R₀<‖y‖}) (cofinal:D.productRadius≤R₀)
    (cut:∀y∈k₀.target,(D.product (0,k₀.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    {I:Type*} {base:Filter I} (r:I→ℝ) (rFar:Tendsto r base atTop)
    (v w:I×GraphUnitSphere→ℝ) (B c:ℝ) (cp:0<c):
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
    let L:=fun z=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (actualWeakErnstU E₀ z))
    let V:=fun z=> (-(L z)⁻¹) • (fun i:Ix3=>met (κ (k.symm z)) (D.a⁻¹ • H.T (κ (k.symm z)))
      (mfderiv NativeSpaceModel STModel (κ∘k.symm) z (endUnitAxis i)))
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
    (∀ᶠi in base,Continuous (fun directionLabel=>v (i,directionLabel)) ∧ Continuous (fun directionLabel=>w (i,directionLabel))) →
    (∀ᶠj in f,∀i,|V (y j) i|≤B*‖D.sameADMMass⁻¹ • y j‖^(-(2:ℝ)+1/24)) →
    Tendsto (fun j=>(v j)^2-c*L (y j)) f (𝓝 0) → Tendsto (fun j=>(w j)^2) f (𝓝 0) →
    (∀ᶠj in f,(G.S (q j)).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
      Tendsto err f (𝓝 0) ∧ Tendsto area f (𝓝 (D.sameADMMass^2)) ∧
      (∀ᶠi in base,Integrable (fun directionLabel=>area (i,directionLabel)*err (i,directionLabel)) m) ∧
      Tendsto (fun i=>∫directionLabel,area (i,directionLabel)*err (i,directionLabel) ∂m) base (𝓝 0) := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N k f y q g Q₁ ψ E₀ L V ν frame area d err m kc ki ss ce ci hs hp unit orth npos nslot ts vc rate vb wb
  have mark:JointOriginalHarmonicMark H D R₀ k:=
    the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart H D k cofinal target cut kc ki
  have Ls:ContDiffOn ℝ ∞ L k.target:=
    (the_same_original_ADM_mark_and_Gauss_chambers_give_smooth_positive_optical_height_on_the_entire_actual_tail
      H D σ sec C θ G.S K G.fE G.X G.db G.b book mark cofinal ce).1
  have finite:m univ≠⊤:=by
    intro h
    have scale:m.real univ=4*Real.pi:=actualNewton_sphere_area
    rw [Measure.real,h,ENNReal.toReal_top] at scale
    linarith only [scale,Real.pi_pos]
  letI:IsFiniteMeasure m:=⟨lt_top_iff_ne_top.mpr finite⟩
  have radius (i:I) (directionLabel:GraphUnitSphere) (hi:0<r i):‖y (i,directionLabel)‖=r i:=by
    have h:‖directionLabel.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp directionLabel.property
    change ‖r i • directionLabel.val‖=r i
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hi,h,mul_one]
  have covered(i:I)(ri:max R₀ 0<r i):∀directionLabel:GraphUnitSphere,y (i,directionLabel)∈k.target:=by
    intro directionLabel
    rw [mark.1]
    change R₀<‖y (i,directionLabel)‖
    rw [radius i directionLabel ((le_max_right _ _).trans_lt ri)]
    exact (le_max_left _ _).trans_lt ri
  let originalError (v₀ w₀:I×GraphUnitSphere→ℝ) := fun j=>
    dot3 (ν j) (testCurrent (G.S (q j)) (G.fE (q j)) (G.X (q j)) (G.b (q j)) (v₀ j) (w₀ j))-2*d j
  have far:Tendsto (fun j=>‖y j‖) f atTop:=the_actual_radii_of_the_whole_original_coordinate_spheres_escape_uniformly_in_all_physical_sphere_labels r rFar
  have rays:Tendsto (fun j:I×GraphUnitSphere=>r j.1) f atTop:=rFar.comp tendsto_fst
  have frames:∀ᶠj in f,(frame j).transpose*(frame j)=1:=Eventually.of_forall fun j=>(actualC30RWholeCoordinateSphereFrame_rows j.2).1
  have normal:∀ᶠj in f,sq3 (ν j)=1:=by
    filter_upwards [rays.eventually_gt_atTop (max R₀ 0)] with j hj
    obtain ⟨norm,_,_⟩:=the_literal_original_coordinate_sphere_needs_no_Hodge_hand_to_measure_its_true_Gauss_outgoing_density
      G k a view (r j.1) L (fun _=>0) (fun _=>0) continuous_const continuous_const (covered j.1 hj) hs hp ts Ls
    exact norm j.2
  have baseLaw (v₀ w₀:I×GraphUnitSphere→ℝ)
      (smooth:∀ᶠi in base,Continuous (fun directionLabel=>v₀ (i,directionLabel)) ∧ Continuous (fun directionLabel=>w₀ (i,directionLabel)))
      (vl:Tendsto (fun j=>(v₀ j)^2-L (y j)) f (𝓝 0)) (wl:Tendsto (fun j=>(w₀ j)^2) f (𝓝 0)):
      (∀ᶠj in f,(G.S (q j)).t*((v₀ j)^2+(w₀ j)^2)≤(v₀ j)^2-(w₀ j)^2) ∧
      Tendsto (originalError v₀ w₀) f (𝓝 0) ∧ Tendsto area f (𝓝 (D.sameADMMass^2)) ∧
      (∀ᶠi in base,Integrable (fun directionLabel=>area (i,directionLabel)*originalError v₀ w₀ (i,directionLabel)) m) ∧
      Tendsto (fun i=>∫directionLabel,area (i,directionLabel)*originalError v₀ w₀ (i,directionLabel) ∂m) base (𝓝 0) := by
    have meas:∀ᶠi in base,AEStronglyMeasurable (fun directionLabel=>area (i,directionLabel)*originalError v₀ w₀ (i,directionLabel)) m:=by
      filter_upwards [rFar.eventually_gt_atTop (max R₀ 0),smooth] with i ri vi
      exact (the_literal_original_coordinate_sphere_needs_no_Hodge_hand_to_measure_its_true_Gauss_outgoing_density
        G k a view (r i) L (fun directionLabel=>v₀ (i,directionLabel)) (fun directionLabel=>w₀ (i,directionLabel)) vi.1 vi.2 (covered i ri) hs hp ts Ls).2.2
    obtain ⟨order,lim,vol,int,out⟩:=
      the_same_final_maximal_section_with_its_own_weak_harmonic_Killing_slope_pays_the_full_integrated_original_outgoing_scalar_comparison
        H D mp mark cut σ sec C θ G.S K G.fE G.X G.db G.b η book m y ν frame v₀ w₀ B ss ce ci
        (fun p=>⟨hs p _ ((C.chart p).map_source (C.memSource p)),hp p _ ((C.chart p).map_source (C.memSource p))⟩)
        unit orth npos nslot far rate frames normal vl wl meas
    exact ⟨order,lim,vol,int,out⟩
  exact the_original_integrated_outgoing_scalar_law_accepts_any_positive_common_seed_calibration_with_the_same_physical_metric_fields_and_area
    m (G.S∘q) (G.fE∘q) (G.X∘q) ν (G.b∘q) (L∘y) d area (D.sameADMMass^2) c cp v w
    baseLaw vc vb wb

#print axioms the_original_final_section_pays_the_entire_scalar_flux_comparison_on_its_actual_complete_ADM_spheres_with_their_true_measure_and_normals
end
end EMClassification.Tod3.C30RSeatFlux
