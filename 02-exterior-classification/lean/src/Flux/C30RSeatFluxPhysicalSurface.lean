import _native_ldh_flux_15.C30RSeatFluxIntegratedRim
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic RestNewton SpinEnd EMClassification.PairedFlux StationaryRicci
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
variable {M Surf:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Surf] [ChartedSpace SpaceModel Surf] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ Surf]

theorem complete_integrated_outgoing_scalar_flux_cancellation_on_the_actual_ADM_spherical_area
    (H:ClassificationInput (M:=M) (S:=Surf)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass)(phase:ℂ)(unit:Complex.normSq phase=1)
    {I U:Type*}[MeasurableSpace U](m:Measure U)[IsFiniteMeasure m]{base:Filter I}(y:I×U→SpaceModel)(g:SpatialCov2)
    (S:I×U→ActualPairSlot)(e X ν:I×U→V3)(v w:I×U→ℝ)(A:ℝ)(frame:I×U→SpinRealMatrix)(orth:∀ᶠj in (base ×ˢ (⊤:Filter U)),(frame j).transpose*frame j=1)
    (far:Tendsto (fun j=>‖y j‖) (base ×ˢ (⊤:Filter U)) atTop)
    (geom:∀ᶠj in (base ×ˢ (⊤:Filter U)),(∀a b,g (y j) a b=g (y j) b a) ∧ (∀x:Tangent,x≠0→0<spinPhysicalQuadratic (g (y j)) x))
    (w0:Tendsto (fun j=>(w j)^2) (base ×ˢ (⊤:Filter U)) (𝓝 0))(nrm:∀ᶠj in (base ×ˢ (⊤:Filter U)),sq3 (ν j)=1):
    let μ:=O.sameADMMass
    let C:=O.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    let Er:=fun p=>C.ernst ψ (restTimeWrittenSlice τ p)
    let Φ:=fun p=>phase*C.complexPotential (restTimeWrittenSlice τ p)
    let L:=fun z=>Real.sqrt (-C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (actualWeakErnstU Er z))
    let γ:=fun z=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ z)
    Tendsto (fun j=>(v j)^2-L (y j)) (base ×ˢ (⊤:Filter U)) (𝓝 0) →
    (∀ᶠj in (base ×ˢ (⊤:Filter U)),OriginalOpticalScalarRimAt γ g Er Φ L (S j) (e j) (X j) (y j) A μ) →
    let dens:=fun j=>‖y j‖^2*restMassNativeSphereTangentGramArea (g (y j)) (frame j)
    let err:=fun j=>dot3 (ν j) (testCurrent (S j) (e j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j))-
      2*dot3 (ν j) (actualNativeFrameD g L (y j))
    (∀ᶠk in base,AEStronglyMeasurable (fun a=>dens (k,a)*err (k,a)) m) →
    (∀ᶠk in base,Integrable (fun a=>dens (k,a)*err (k,a)) m) ∧
      Tendsto (fun k=>∫a,dens (k,a)*err (k,a) ∂m) base (𝓝 0) := by
  intro μ C ψ Er Φ L γ v0 raw dens err measurable
  have scalar:=original_spacetime_pays_the_complete_scalar_flux_from_its_true_optical_graph_and_field_registration H τ O mp phase unit y g S e X ν v w A far geom w0 nrm v0 raw
  have area:=original_weak_graph_has_an_actual_uniform_angular_area_law H τ O mp y g (fun j=>(S j).n) X A frame far orth (raw.mono (fun _ k=>k.graph))
  have zero:=area.mul scalar.2.2
  rw [mul_zero] at zero
  exact uniformly_small_measurable_flux_on_finite_angular_measure_has_zero_integral m (fun j=>dens j*err j) measurable zero

#print axioms complete_integrated_outgoing_scalar_flux_cancellation_on_the_actual_ADM_spherical_area
end
end EMClassification.Tod3.C30RSeatFlux
