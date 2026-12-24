import _native_ldh_flux_15.C30RSeatFluxParityGraph

/-! Fully coupled outgoing scalar law. Both sides of the flux identity now
use the one original selected geometry, not two independently registered
families of measured current vectors or electromagnetic rows. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


theorem the_same_original_geometry_gives_its_integrated_outgoing_scalar_law_in_every_genuine_ADM_chart_orientation
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) {R₀:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot)(K:OrbitSpace H.flow H.outside→M3)
    (e X db:OrbitSpace H.flow H.outside→V3)(b:OrbitSpace H.flow H.outside→ℝ)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (S₀ q) (K q) (e q) (X q) (db q) (b q))
    {I U:Type*}[MeasurableSpace U](m:Measure U)[IsFiniteMeasure m]{base:Filter I}
    (y:I×U→SpaceModel)(ν:I×U→V3)(frame:I×U→SpinRealMatrix)(v w:I×U→ℝ)(A:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let f:=base ×ˢ (⊤:Filter U)
    let q:=fun j=>k.symm (y j)
    let g:=originalSelectedHarmonicMetric C k
    let Q:=fun j=>(originalSelectedHarmonicTriad C k (y j)).transpose
    let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
    let F₀:=fun z=>phase*D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ z)
    let L:=fun z=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (actualWeakErnstU E₀ z))
    let γ:=fun z=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z)
    let area:=fun j=>‖y j‖^2*restMassNativeSphereTangentGramArea (g (y j)) (frame j)
    let err:=fun j=>dot3 (ν j) (testCurrent (S₀ (q j)) (e (q j)) (X (q j)) (b (q j)) (v j) (w j))-
      2*dot3 (Q j *ᵥ ν j) (actualNativeFrameD g L (y j))
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p, let h:=C.metric p (C.chart p p)
      (∀i j,h i j=h j i) ∧ (∀z:Tangent,z≠0→0<spinPhysicalQuadratic h z)) →
    Tendsto (fun j=>‖y j‖) f atTop →
    (∀ᶠj in f,ActualGraphOnMeasuredOpticalMetric (γ (y j)) (g (y j)) (L (y j)) (S₀ (q j)).n
       (Q j *ᵥ X (q j)) A ‖D.sameADMMass⁻¹ • y j‖) →
    (∀ᶠj in f,(frame j).transpose*(frame j)=1) → (∀ᶠj in f,sq3 (ν j)=1) →
    Tendsto (fun j=>(v j)^2-L (y j)) f (𝓝 0) → Tendsto (fun j=>(w j)^2) f (𝓝 0) →
    (∀ᶠi in base,AEStronglyMeasurable (fun a=>area (i,a)*err (i,a)) m) →
    (∀ᶠj in f,(S₀ (q j)).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
      Tendsto err f (𝓝 0) ∧ Tendsto area f (𝓝 (D.sameADMMass^2)) ∧
      (∀ᶠi in base,Integrable (fun a=>area (i,a)*err (i,a)) m) ∧
      Tendsto (fun i=>∫a,area (i,a)*err (i,a) ∂m) base (𝓝 0) :=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro f q g Q phase ψ E₀ F₀ L γ area err cs ci gram far graph ortho units v0 w0 meas
  let sf:=fun j=>changePairedFrame (Q j) (S₀ (q j))
  let ef:=fun j=>Q j *ᵥ e (q j)
  let xf:=fun j=>signedComparisonShift (Q j) (X (q j))
  let nf:=fun j=>Q j *ᵥ ν j
  have ps:Complex.normSq phase=1:=by simpa [phase,Complex.normSq_apply,pow_two] using Real.cos_sq_add_sin_sq θ
  have land:∀ᶠj in f,y j∈k.target:=(far.eventually_gt_atTop R₀).mono (fun _ z=>by rw [mark.1];exact z)
  have data:∀ᶠj in f,
      ((∀i l,g (y j) i l=g (y j) l i) ∧ (∀z:Tangent,z≠0→0<spinPhysicalQuadratic (g (y j)) z)) ∧
      OriginalOpticalScalarRimAt γ g E₀ F₀ L (sf j) (ef j) (xf j) (y j) A D.sameADMMass ∧
      sq3 (nf j)=1 ∧
      dot3 (nf j) (testCurrent (sf j) (ef j) (xf j) (-(actualWeakErnstP E₀ (y j)).im) (v j) (w j))=
        dot3 (ν j) (testCurrent (S₀ (q j)) (e (q j)) (X (q j)) (b (q j)) (v j) (w j)):=by
    filter_upwards [land,graph,units] with j hy gj norm
    obtain ⟨s,p,r,bv,un,c⟩:=the_true_optical_graph_gives_all_ADM_scalar_flux_inputs_in_either_orientation_of_the_measured_frame
      H D mark σ sec C θ (y j) hy (S₀ (q j)) (K (q j)) (e (q j)) (X (q j)) (db (q j)) (b (q j)) A
      (book _) (cs _) (ci _) (gram _).1 (gram _).2 gj
    have sq:sq3 (nf j)=1:=by
      change dot3 (Q j *ᵥ ν j) (Q j *ᵥ ν j)=1
      have id:(Q j).transpose*(Q j)=1:=un
      rw [dot_on_transposed_legs,Matrix.mulVec_mulVec,id,Matrix.one_mulVec]
      exact norm
    refine ⟨⟨s,p⟩,r,sq,?_⟩
    rw [←show b (q j)= -(actualWeakErnstP E₀ (y j)).im from bv]
    exact c (ν j) (b (q j)) (v j) (w j)
  have result:=original_spacetime_pays_the_complete_scalar_flux_from_its_true_optical_graph_and_field_registration
    H τ D mp phase ps y g sf ef xf nf v w A far (data.mono (fun _ h=>h.1)) w0 (data.mono (fun _ h=>h.2.2.1)) v0 (data.mono (fun _ h=>h.2.1))
  have costs:Tendsto err f (𝓝 0):=result.2.2.congr' (data.mono (fun j d=>by apply congrArg (fun z:ℝ=>z-2*dot3 (nf j) (actualNativeFrameD g L (y j))) d.2.2.2))
  have areas:=original_weak_graph_has_an_actual_uniform_angular_area_law H τ D mp y g (fun j=>(S₀ (q j)).n) (fun j=>Q j *ᵥ X (q j)) A frame far ortho graph
  have joint:=areas.mul costs
  rw [mul_zero] at joint
  obtain ⟨integrable,lim⟩:=uniformly_small_measurable_flux_on_finite_angular_measure_has_zero_integral m (fun j=>area j*err j) meas joint
  exact ⟨result.1,costs,areas,integrable,lim⟩

#print axioms the_same_original_geometry_gives_its_integrated_outgoing_scalar_law_in_every_genuine_ADM_chart_orientation
end
end EMClassification.Tod3.C30RSeatFlux
