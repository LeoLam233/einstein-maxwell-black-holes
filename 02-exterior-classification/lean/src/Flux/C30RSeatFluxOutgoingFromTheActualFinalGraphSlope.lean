import _native_ldh_flux_15.C30RSeatFluxOriginalHarmonicGraphFromOneGaussBook
import _native_ldh_flux_15.C30RSeatFluxParitySections

/-! The same outgoing scalar flux of the final section, now using its
own physical weak slope on the true harmonic ADM tail. No separate family
of optical metrics or shifts is a premise. All Maxwell and Gauss entries,
the measures and the comparison current belong to the one chosen section. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry Recovery ChartCovariance EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_same_final_maximal_section_with_its_own_weak_harmonic_Killing_slope_pays_the_full_integrated_original_outgoing_scalar_comparison
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) {R₀:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k)
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (η:(p:M)→TVec p)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q))
    {I U:Type*} [MeasurableSpace U] (m:Measure U) [IsFiniteMeasure m] {base:Filter I}
    (y:I×U→SpaceModel) (ν:I×U→V3) (frame:I×U→SpinRealMatrix) (v w:I×U→ℝ) (A:ℝ) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let n:=fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let f:=base ×ˢ (⊤:Filter U)
    let q:=fun j=>k.symm (y j)
    let g:=originalSelectedHarmonicMetric C k
    let Q:=fun j=>(originalSelectedHarmonicTriad C k (y j)).transpose
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
    let L:=fun z=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (SwitchedFlux.actualWeakErnstU E₀ z))
    let V:=fun z=> (-(L z)⁻¹) • (fun i:Ix3=>met (κ (k.symm z)) (D.a⁻¹ • H.T (κ (k.symm z)))
      (mfderiv NativeSpaceModel STModel (κ∘k.symm) z (endUnitAxis i)))
    let area:=fun j=>‖y j‖^2*restMassNativeSphereTangentGramArea (g (y j)) (frame j)
    let err:=fun j=>dot3 (ν j) (testCurrent (S₀ (q j)) (Ef (q j)) (X (q j)) (b (q j)) (v j) (w j))-
      2*dot3 (Q j *ᵥ ν j) (actualNativeFrameD g L (y j))
    ContMDiff CutModel STModel ∞ σ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p,let h:=C.metric p (C.chart p p);(∀i j,h i j=h j i) ∧ (∀x:Tangent,x≠0→0<spinPhysicalQuadratic h x)) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀u:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p u)=0) →
    (∀p,0<n p) → (∀p,(S₀ p).n=n p) →
    Tendsto (fun j=>‖y j‖) f atTop →
    (∀ᶠj in f,∀i,|V (y j) i|≤A*‖D.sameADMMass⁻¹ • y j‖^(-(2:ℝ)+1/24)) →
    (∀ᶠj in f,(frame j).transpose*(frame j)=1) → (∀ᶠj in f,sq3 (ν j)=1) →
    Tendsto (fun j=>(v j)^2-L (y j)) f (𝓝 0) → Tendsto (fun j=>(w j)^2) f (𝓝 0) →
    (∀ᶠi in base,AEStronglyMeasurable (fun a=>area (i,a)*err (i,a)) m) →
    (∀ᶠj in f,(S₀ (q j)).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
      Tendsto err f (𝓝 0) ∧ Tendsto area f (𝓝 (D.sameADMMass^2)) ∧
      (∀ᶠi in base,Integrable (fun a=>area (i,a)*err (i,a)) m) ∧
      Tendsto (fun i=>∫a,area (i,a)*err (i,a) ∂m) base (𝓝 0) := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met n f q g Q ψ E₀ L V area err ss ce ci gram unit orth np nslot far rate frames normal vb wb meas
  let r₀:=max D.cutRadius 0+1
  have rr:D.cutRadius<r₀:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rpos:0<r₀:=(le_max_right _ _).trans_lt (lt_add_one _)
  have ratio:Tendsto (fun j=>L (y j)/‖y j‖) f (𝓝 D.sameADMMass⁻¹):=
    (actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime H τ D mp r₀ rr rpos y far).1
  have Lpos:∀ᶠj in f,0<L (y j):=by
    filter_upwards [ratio.eventually_const_lt (show 0<D.sameADMMass⁻¹ from inv_pos.mpr mp),far.eventually_gt_atTop 0] with j price p
    simpa only [zero_mul] using (lt_div_iff₀ p).mp price
  let R:=max D.cutRadius D.productRadius
  have full:∀ᶠj in f,ActualGraphOnMeasuredOpticalMetric
      (restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ (y j)))
      (g (y j)) (L (y j)) (S₀ (q j)).n (Q j *ᵥ X (q j)) A ‖D.sameADMMass⁻¹ • y j‖ := by
    filter_upwards [far.eventually_gt_atTop R₀,far.eventually_gt_atTop R,Lpos,rate] with j ht hr lpos ratej
    have hy:y j∈k.target:=by rw [mark.1];exact ht
    exact (the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
      H D σ sec C θ mark cut R (le_max_left _ _) (le_max_right _ _) (y j) hy hr
      (S₀ (q j)) (K (q j)) (Ef (q j)) (X (q j)) (db (q j)) (b (q j)) A η (book (q j))
      ss (ce (q j)) (ci (q j)) unit orth np (nslot (q j)) (gram (q j)).1 (gram (q j)).2 lpos).2 ratej
  exact (actual_common_section_identifications_imply_its_entire_orientation_free_outgoing_law
    H D σ sec C θ S₀ K Ef X db b book ce ci gram) mp mark m y ν frame v w A far full frames normal vb wb meas

#print axioms the_same_final_maximal_section_with_its_own_weak_harmonic_Killing_slope_pays_the_full_integrated_original_outgoing_scalar_comparison
end
end EMClassification.Tod3.C30RSeatFlux
