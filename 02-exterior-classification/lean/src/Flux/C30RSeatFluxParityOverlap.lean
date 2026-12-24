import _native_ldh_flux_15.C30RSeatFluxParityRows
import _native_ldh_flux_15.C30RSeatFluxUnsignedTriad
import _native_ldh_flux_15.C30RSeatFluxHarmonicMatch

/-! No mark alignment, prescribed potential values, Maxwell rows, or current
vector matching: a genuine metric pullback in the orientation of the selected
ADM end suffices to read the actual chosen chamber in its own Cartesian frame. -/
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


theorem the_real_original_chamber_gives_its_four_harmonic_ADM_rows_without_choosing_an_orientation
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {R₀:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ) (y:SpaceModel) (hy:y∈k.target)
    (g:SpatialCov2) (s:ActualPairSlot) (K:M3) (Ef X db:V3) (b:ℝ):
    let q:=k.symm y
    let e:=C.chart q
    let T:=fun z=>e (k.symm z)
    let h:=C.metric q
    let J:=actualSpatialTransferMatrix (fderiv ℝ T y)
    let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
    let F₀:=fun z=>phase*D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ z)
    ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q s K Ef X db b →
    DifferentiableAt ℝ T y → g y=J.transpose*h (T y)*J →
    (∀i j,h (T y) i j=h (T y) j i) → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h (T y)) v) →
    (∀i j,g y i j=g y j i) → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g y) v) →
    ∃R:SpinRealMatrix,R.transpose*R=1 ∧ R*R.transpose=1 ∧
      J*actualSpinFrame (g y)=actualSpinFrame (h (T y))*R ∧
      s.p=(actualWeakErnstP E₀ y).re ∧ s.a=(actualWeakErnstC E₀ F₀ y).re ∧ s.j=(actualWeakErnstC E₀ F₀ y).im ∧ b= -(actualWeakErnstP E₀ y).im ∧
      PaperFourRows g y (changePairedFrame R.transpose s) (R.transpose *ᵥ Ef) (signedComparisonShift R.transpose X) E₀ F₀ ∧
      ∀n:V3,∀u v w:ℝ, dot3 (R.transpose *ᵥ n) (testCurrent (changePairedFrame R.transpose s)
        (R.transpose *ᵥ Ef) (signedComparisonShift R.transpose X) u v w)=dot3 n (testCurrent s Ef X u v w) :=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e T h J phase ψ E₀ F₀ book dT pull hs hp gs gp
  obtain ⟨N,nq,read,marked,rot,safe,metric,old,sp,sa,sj,rows⟩:=book
  let α:=D.a⁻¹
  let src:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ src
  let U:=originalU Er
  let Φ:=fun z:E=>phase*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
  let Fraw:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let F:=actualRecoveryNativeOriginalComplexTensor src Fraw (actualOrientedDual D.orientation H.g Fraw)
  let L:=N.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
  let ι:=restTimeWrittenSlice 0
  let E₁:=Er∘ι
  let P₁:=Φ∘ι
  let z:=ι (T y)
  have rin:z∈N.dom:=marked
  have srcP:ActualOriginalRotationChart N.dom N.metric Er Φ F L:=rot
  have un:U z≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator N.dom N.metric Er Φ F L srcP z rin (safe z rin)
  have ud:DifferentiableAt ℝ U z:=(((actual_originalU_smooth_on N.dom Er srcP.ernst.ernstSmooth) z rin).contDiffAt (srcP.ernst.isOpen.mem_nhds rin)).differentiableAt (by simp)
  have fd:DifferentiableAt ℝ Φ z:=((srcP.phiSmooth z rin).contDiffAt (srcP.ernst.isOpen.mem_nhds rin)).differentiableAt (by simp)
  have di:DifferentiableAt ℝ ι (T y):=(rest_time_written_slice_hasFDerivAt 0 (T y)).differentiableAt
  have erD:DifferentiableAt ℝ Er z:=((srcP.ernst.ernstSmooth z rin).contDiffAt (srcP.ernst.isOpen.mem_nhds rin)).differentiableAt (by simp)
  have eD:DifferentiableAt ℝ E₁ (T y):=erD.comp (T y) di
  have ui:DifferentiableAt ℝ (actualWeakErnstU E₁) (T y):=by
    change DifferentiableAt ℝ (fun v=>(1-E₁ v)/2) (T y)
    apply (((differentiableAt_const (1:ℂ)).sub eD).mul (differentiableAt_const ((2:ℂ)⁻¹))).congr_of_eventuallyEq
    exact Eventually.of_forall (fun v=>show (1-E₁ v)/2=(1-E₁ v)*(2:ℂ)⁻¹ from div_eq_mul_inv _ _)
  have un₁:actualWeakErnstU E₁ (T y)≠0:=un
  have fi:DifferentiableAt ℝ P₁ (T y):=fd.comp (T y) di
  have pd:DifferentiableAt ℝ (actualWeakErnstP E₁) (T y):=(ui.inv un₁).sub (differentiableAt_const _)
  have cd:DifferentiableAt ℝ (actualWeakErnstC E₁ P₁) (T y):=by
    change DifferentiableAt ℝ (fun x=>P₁ x/actualWeakErnstU E₁ x) (T y)
    apply (fi.mul (ui.inv un₁)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun v=>show P₁ v/actualWeakErnstU E₁ v=P₁ v*(actualWeakErnstU E₁ v)⁻¹ from div_eq_mul_inv _ _)
  have germs:=a_true_selected_affine_room_carries_the_correct_ADM_Ernst_and_Maxwell_pullback_germs_on_every_overlap H D mark σ sec e y hy (C.memSource q) phase N read
  have he:E₀=ᶠ[𝓝 y] E₁∘T:=germs.1.symm
  have hf:F₀=ᶠ[𝓝 y] P₁∘T:=germs.2.symm
  have ee:E₀ y=E₁ (T y):=he.eq_of_nhds
  have ff:F₀ y=P₁ (T y):=hf.eq_of_nhds
  have pv:actualWeakErnstP E₁ (T y)= -(knActualOriginalReducedSecondPotential Er z):=by
    change (U z)⁻¹-1= -(-(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2))
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
    field_simp [un] <;> ring
  have p0:actualWeakErnstP E₀ y=actualWeakErnstP E₁ (T y):=congrArg (fun x:ℂ=>((1-x)/2)⁻¹-1) ee
  have c0:actualWeakErnstC E₀ F₀ y=actualWeakErnstC E₁ P₁ (T y):=by
    change F₀ y/((1-E₀ y)/2)=P₁ (T y)/((1-E₁ (T y))/2)
    rw [ee,ff]
  let R:=actualSpinCoframe (h (T y))*J*actualSpinFrame (g y)
  obtain ⟨ot,rt,legs⟩:=each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad
    (h (T y)) (g y) J hs hp gs gp pull
  have ro:R.transpose.transpose*R.transpose=1:=by simpa only [Matrix.transpose_transpose] using rt
  have bv:b=(knActualOriginalReducedSecondPotential Er z).im:=by
    obtain ⟨_,_,_,_,_,_,_,_,val,_⟩:=old
    exact val
  refine ⟨R,ot,rt,legs,?_,?_,?_,?_,?_,?_⟩
  · rw [p0,pv,Complex.neg_re];exact sp
  · rw [c0];exact sa
  · rw [c0];exact sj
  · rw [p0,pv,Complex.neg_im,neg_neg];exact bv
  · exact the_actual_four_Maxwell_rows_transport_through_either_cartesian_orientation h g T (fderiv ℝ T y) y dT.hasFDerivAt R rt legs E₁ P₁ E₀ F₀ he hf pd cd s Ef X rows
  · intro n u v w
    exact actual_scalar_current_transports_through_either_orientation_with_the_same_physical_normal R.transpose ro s Ef X n u v w

#print axioms the_real_original_chamber_gives_its_four_harmonic_ADM_rows_without_choosing_an_orientation
end
end EMClassification.Tod3.C30RSeatFlux
