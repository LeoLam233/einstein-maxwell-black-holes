import C30RSeatSpin.OriginalPhysicalTheSameFinalTangentPairReadsItsTwoFiniteDiracFormsFromItsOneLiteralOriginalFourFieldArray

/-! The actual signed finite graph and its positive quotient page
have exactly the same original spacetime events. Hence their
three derivative columns agree. The clock-free rank commutes
with the actual spacetime writer, without extending the graph's
global stationary time across the omitted foot. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery
  ChartCovariance StationaryRicci StationaryTransform
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

/-- Each local horizontal rank vector writes its actual physical
counterpart in the unchanged signed four-writer. -/
theorem the_same_true_clock_free_tangent_rank_is_transported_by_its_actual_physical_spacetime_columns
    (B G : ChartBilinear) (T S : SpaceTimeModel) (L : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (g : ∀u v,B u v=G (L u) (L v)) (t : L T=S) (v : SpaceTimeModel) :
    L (knActualPhysicalClockFreeHorizontalFaceRank B T v)=
      knActualPhysicalClockFreeHorizontalFaceRank G S (L v) := by
  change L (v+(-(1+B T T)⁻¹ * B T v) • T)=
    L v+(-(1+G S S)⁻¹ * G S (L v)) • S
  rw [map_add,map_smul,g T T,g T v,t]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M] [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

set_option maxRecDepth 6400 in
set_option maxHeartbeats 6800000 in
theorem the_same_actual_finite_graph_event_reads_its_unmodified_original_Gauss_curvature_and_electric_rows_in_the_actual_signed_writer
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (y : SpaceModel)
    (X : SpaceTimeModel→M) (J : SpaceModel→SpaceTimeModel)
    (js : ContDiffAt ℝ ∞ J y) (xs : ContMDiffAt STModel STModel ∞ X (J y))
    (B : ChartBilinear) (T : SpaceTimeModel) (C : Ix4→ChartBilinear) (θ : ℝ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let F := κ∘k.symm
    let q := k.symm y
    let x := κ q
    let L := mfderiv STModel STModel X (J y)
    let D₀ := fderiv ℝ J y
    let D₁ := mfderiv NativeSpaceModel STModel F y
    let T₁ := D.a⁻¹ • H.T x
    let U := (1-knActualRawPhysicalMarkedErnst H D x)/2
    let Φ := Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D x
    let h := 1+B T T
    let R := knActualPhysicalClockFreeHorizontalFaceRank B T
    let Q := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ x
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffAt NativeSpaceModel CutModel ∞ k.symm y →
    F=ᶠ[𝓝 y] X∘J →
    (∀a b,B a b=H.g x (L a) (L b)) →
    L T=T₁ →
    (∀i a b,C i a b=actualSameFinalOriginalFourPhysicalFormSlots H D θ x i (L a) (L b)) →
    U≠0 →
    (∀v,D₁ v=L (D₀ v)) ∧ ∀ v w : SpaceModel,
      Q.1 (D₁ v) (D₁ w)=(∑ i:Ix4,
        actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ h i*C i (R (D₀ v)) (R (D₀ w))) ∧
      Q.2 (D₁ v) (D₁ w)=trueFinitePairedElectricFormValue U Φ h C (R (D₀ v)) (R (D₀ w)) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro κ F q x L D₀ D₁ T₁ U Φ h R Q ss ks eq gp tp cp un
  have jM : ContMDiffAt NativeSpaceModel STModel ∞ J y :=
    contMDiffAt_iff_contDiffAt.mpr js
  have jD : MDifferentiableAt NativeSpaceModel STModel J y := jM.mdifferentiableAt (by simp)
  have jD₀ : mfderiv NativeSpaceModel STModel J y=D₀ := by rw [mfderiv_eq_fderiv]
  have jHas : HasMFDerivAt NativeSpaceModel STModel J y D₀ := jD₀ ▸ jD.hasMFDerivAt
  have xHas : HasMFDerivAt STModel STModel X (J y) L := (xs.mdifferentiableAt (by simp)).hasMFDerivAt
  have comp := (xHas.comp y jHas).congr_of_eventuallyEq eq
  have dl : D₁=L.comp D₀ := comp.mfderiv
  have κs : ContMDiff CutModel STModel ∞ κ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  let dq := mfderiv NativeSpaceModel CutModel k.symm y
  let jκ := mfderiv CutModel STModel κ q
  have dqcomp : D₁=jκ.comp dq :=
    mfderiv_comp y (κs.contMDiffAt.mdifferentiableAt (by simp)) (ks.mdifferentiableAt (by simp))
  have col (v : SpaceModel) : D₁ v=L (D₀ v) := by rw [dl]; rfl
  have colq (v : SpaceModel) : D₁ v=jκ (dq v) := by rw [dqcomp]; rfl
  let R₁ := knActualPhysicalClockFreeHorizontalFaceRank (H.g x) T₁
  have rank (v : SpaceModel) : L (R (D₀ v))=R₁ (D₁ v) := by
    rw [col]
    exact the_same_true_clock_free_tangent_rank_is_transported_by_its_actual_physical_spacetime_columns
      B (H.g x) T T₁ L gp tp (D₀ v)
  have hq : 1+H.g x T₁ T₁=h := by
    change 1+H.g x T₁ T₁=1+B T T
    rw [gp T T,tp]
  have slots (i : Ix4) (v w : SpaceModel) :
      actualSameFinalOriginalFourPhysicalFormSlots H D θ x i (R₁ (D₁ v)) (R₁ (D₁ w))=
        C i (R (D₀ v)) (R (D₀ w)) := by
    rw [←rank v,←rank w]
    exact (cp i _ _).symm
  refine ⟨col,?_⟩
  intro v w
  have same := the_actual_final_section_reads_its_original_horizontal_finite_curvature_and_electric_forms_from_the_same_physical_four_slots
    H D σ sec ss q θ un (dq v) (dq w)
  let a := jκ (dq v)
  let b := jκ (dq w)
  let h₁ := 1+H.g x T₁ T₁
  let C₁ := actualSameFinalOriginalFourPhysicalFormSlots H D θ x
  have aeq : a=D₁ v := (colq v).symm
  have beq : b=D₁ w := (colq w).symm
  have heq : h₁=h := hq
  have omega : Q.1 a b=(∑ i:Ix4,
      actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ h₁ i*C₁ i (R₁ a) (R₁ b)) := same.1
  have eform : Q.2 a b=trueFinitePairedElectricFormValue U Φ h₁ C₁ (R₁ a) (R₁ b) := same.2
  rw [aeq,beq,heq] at omega eform
  refine ⟨omega.trans ?_,eform.trans ?_⟩
  · simp only [C₁,slots]
  · unfold trueFinitePairedElectricFormValue
    simpa only [C₁,slots]

#print axioms the_same_true_clock_free_tangent_rank_is_transported_by_its_actual_physical_spacetime_columns
#print axioms the_same_actual_finite_graph_event_reads_its_unmodified_original_Gauss_curvature_and_electric_rows_in_the_actual_signed_writer
end
end EMClassification.Tod3.C30RSeatFlux
