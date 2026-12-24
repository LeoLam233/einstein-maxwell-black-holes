import integration_tod3.RecoveryActualTheRegisteredNativeStaticForwardMetricAndSecondFieldYieldTheOriginalGlobalSliceSlots

/-! Join the real, registered s=0 section calculation to the full
original DOC. The static scalar identity with its positive spatial
metric forces the physical shift to vanish; the actual primitive's
spatial gauge therefore vanishes too. The three scalar first-order
equations and the zero cost on the true electromagnetic normal slots
then suffice. Neither a global forward tensor equation nor an inverse
field/model identification is among these local data. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform PairedGeometry KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryNativeOriginalComplexTensor (s:SpaceTimeModel→M) (E B:MetricField M) : SpaceTimeModel→Two:=
  fun y i j=>⟨restMassActualNativeSpacetimeTensorPull s E y i j,restMassActualNativeSpacetimeTensorPull s B y i j⟩

theorem actual_recovery_the_zero_static_scalar_constant_uses_the_actual_positive_spatial_metric
    (h:SpinRealMatrix) (X:SpaceModel) (b:ℝ)
    (pos:∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic h v)
    (total:spinPhysicalQuadratic h X.ofLp+b^2=0) : X=0 ∧ b=0 := by
  have x0:X.ofLp=0:=by
    by_contra no
    have p:=pos X.ofLp no
    nlinarith [sq_nonneg b]
  have eq:X=0:=by apply PiLp.ext;intro i;exact congrFun x0 i
  have b0:b=0:=by rw [x0] at total;simp [spinPhysicalQuadratic] at total;exact total
  exact ⟨eq,b0⟩

theorem actual_recovery_the_genuine_registered_zero_cost_and_scalar_static_branch_prove_the_original_native_section
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=H.actualOrbitProjection z
    let e:=A.chart q
    let W₀:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun v:SpaceTimeModel=>(restMassActualProductChartRead W₀ e D.a⁻¹ v).val
    let y:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W₀ e D.a⁻¹) z.val
    let n:=fun v:SpaceTimeModel=>Real.exp (u (e.symm (restActualGraphProjection v)))
    let E:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Fold:=actualRecoveryNativeOriginalComplexTensor s E (actualOrientedDual D.orientation H.g E)
    let gold:=restMassActualNativeSpacetimeTensorPull s H.g
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target → ContDiffOn ℝ ∞ (u ∘ e.symm) e.target →
    ∀(Ω:Set SpaceTimeModel) (Er Φ:SpaceTimeModel→ℂ) (Cor:SpaceTimeModel→Two)
      (_:ActualOriginalRotationChart Ω gold Er Φ Fold Cor) (w:SpaceTimeModel→V4),
    let t:=Real.pi/2
    let U:=originalU Er
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric gold U W t
    let F₁:=registeredAngleFirst U Φ Fold Cor W t
    let F₂:=registeredAngleSecond U Cor W t
    let N:=restMassTrueGraphLapse G
    let nrm:=restMassTrueGraphNormal G y
    let X:=actualRecoveryTrueProductShift G y
    let h:=restMassPhysicalSpatialBlock G y
    let E₂:=fun v=> -frameTwoEval (readRealTwo F₂ y) nrm.ofLp v
    (∀i,ContDiffOn ℝ ∞ (fun v=>w v i) Ω) → (∀v∈Ω,w v 0=1-registeredAngleD U t v) →
    (∀v∈Ω,dOne (dChartOne (fun ξ=>realToComplexSlot (w ξ)) v)=registeredPrimitiveTheta U Cor 0 v) → y∈Ω →
    N=ᶠ[𝓝 y] n → h=A.metric q (e q) →
    MetricConnectionAt G y → (∀a:Ix3→ℝ,a≠0→0<spinPhysicalQuadratic h a) →
    (∀i:Ix3,w y i.succ= -registeredAngleD U t y*(∑a:Ix3,h i a*X a)) →
    ∀(sg p β b d₀:ℝ),(sg=1 ∨ sg= -1) → 0<p → 0≤β → d₀=0 →
      p^2-(N y)^2=d₀^2 → 1-β^2-d₀^2=0 → spinPhysicalQuadratic h X.ofLp+b^2=1-β^2-d₀^2 →
      U y=(1+p-b*Complex.I)⁻¹ → Φ y=β*U y →
      (∀i:Ix3,fderiv ℝ N y (eAxis i.succ)=p*E₂ (frameUnit i.succ)) →
      ∃J:FourMatrix,ηLorentzFour=J.transpose*G y*J ∧ 0<sg*J.det ∧ J *ᵥ frameUnit 0=nrm.ofLp ∧
        ∀S₀:ActualPairSlot,defectQuadratic S₀=0 →
          (∀i:Ix3,S₀.E₁ i= -((J.transpose*readRealTwo F₁ y*J) 0 i.succ)) →
          (∀i:Ix3,S₀.B₁ i= -((J.transpose*physicalPointDual (G y) (readRealTwo F₁ y) sg*J) 0 i.succ)) →
          (∀i:Ix3,S₀.magnetic i= -((J.transpose*physicalPointDual (G y) (readRealTwo F₂ y) sg*J) 0 i.succ)) →
          actualRecoveryOriginalForwardStaticSliceSlots H D σ A u θ z := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e W₀ s y n E Fold gold σs es ei us Ω Er Φ Cor R w t U W G F₁ F₂ N nrm X h E₂ ws wt wc hy germ hs conn pos gspec sg p β b d₀ sign plus βpos d0 roots constant balance phase pot first
  obtain ⟨X0,b0⟩:=actual_recovery_the_zero_static_scalar_constant_uses_the_actual_positive_spatial_metric h X b pos (balance.trans constant)
  have npos:0<N y:=germ.eq_of_nhds.symm ▸ Real.exp_pos _
  have bbound:b^2≤1-β^2-d₀^2:=by rw [constant,b0];norm_num
  obtain ⟨pN,_,_,_,_,_,scale⟩:=actual_recovery_positive_static_real_phase_and_transformation_scale_are_forced npos plus βpos d0 roots constant bbound (U y) phase
  have scalar (i:Ix3):fderiv ℝ N y (eAxis i.succ)=N y*E₂ (frameUnit i.succ):=pN ▸ first i
  obtain ⟨J,jg,jp,jn,read⟩:=actual_recovery_registered_positive_static_equality_supplies_the_complete_forward_section_before_any_model
    Ω gold Er Φ Fold Cor R w ws wt wc y hy sg sign p β b d₀ npos plus βpos d0 roots constant bbound phase pot conn pos X0 scalar
  refine ⟨J,jg,jp,jn,?_⟩
  intro S₀ cost e₁ b₁ b₂
  obtain ⟨_,gm,em,_,all⟩:=read S₀ cost e₁ b₁ b₂
  have orig:n y=actualRecoveryOriginalOrbitLapse H u z.val:=by
    have pnt:s y=z.val:=(actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ A z σs es ei).1
    have read:actualRecoveryOriginalOrbitLapse H u (s y)=n y:=(actual_recovery_the_native_sheared_product_measures_the_original_clock_space_and_lapse H D σ A u q y).2.1
    rw [pnt] at read;exact read.symm
  have eq:N y=actualRecoveryOriginalOrbitLapse H u z.val:=germ.eq_of_nhds.trans orig
  let K:=mpScale (actualRecoveryOriginalOrbitLapse H u z.val)
  have sc:registeredAngleD U t y=K:=by
    change Complex.normSq (chiAngle (U y) (Real.pi/2))=_
    rw [kn_sZero_actual_angle_uses_U,scale,eq]
  have zero (i:Ix3) : w y i.succ=0:=by rw [gspec,X0];simp
  have w0:w y 0=1-K:=(wt y hy).trans (congrArg (fun a:ℝ=>1-a) sc)
  have gm₀:G y=K • ((actualRankA stationTime (w y) K).transpose*gold y*actualRankA stationTime (w y) K):=by
    change G y=mpScale (N y) • ((actualRankA stationTime (w y) (mpScale (N y))).transpose*gold y*actualRankA stationTime (w y) (mpScale (N y))) at gm
    rwa [eq] at gm
  have ep:readRealTwo F₂ y=(actualRankA stationTime (w y) K).transpose*restMassActualNativeSpacetimeTensorPull s E y*actualRankA stationTime (w y) K:=by
    change readRealTwo F₂ y=(actualRankA stationTime (w y) (mpScale (N y))).transpose*restMassActualNativeSpacetimeTensorPull s E y*actualRankA stationTime (w y) (mpScale (N y)) at em
    rwa [eq] at em
  have full:actualRecoveryForwardStaticSlots (actualRecoveryOriginalOrbitLapse H u z.val) (A.metric q (e q))
      (eAxis 0) (axisRead 0).toLinearMap (fderiv ℝ n y).toLinearMap restActualGraphProjection.toLinearMap
      (actualRecoveryRealTwoLegs (chartB G y)) (actualRecoveryRealTwoLegs (chartB (readRealTwo F₂) y)):=by
    change actualRecoveryForwardStaticSlots (N y) h (eAxis 0) (axisRead 0).toLinearMap (fderiv ℝ N y).toLinearMap restActualGraphProjection.toLinearMap _ _ at all
    rwa [eq,hs,germ.fderiv_eq] at all
  exact actual_recovery_the_same_adapted_local_positive_static_rank_equations_imply_the_entire_original_forward_slice H D σ A u θ z σs es ei us G (readRealTwo F₂) (w y) w0 zero gm₀ ep full

#print axioms actual_recovery_the_zero_static_scalar_constant_uses_the_actual_positive_spatial_metric
#print axioms actual_recovery_the_genuine_registered_zero_cost_and_scalar_static_branch_prove_the_original_native_section
end
end EMClassification.Tod3.Recovery