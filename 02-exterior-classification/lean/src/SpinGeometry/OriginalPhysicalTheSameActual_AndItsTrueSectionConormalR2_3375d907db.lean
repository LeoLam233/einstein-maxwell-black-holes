import C30RSeatSpin.OriginalPhysicalTheActualPositiveFiniteWriterCarriesTheSameFinalGaussNormalClockAndStationaryCovectorR3
import TOD2_FORWARD_KN_ACTUAL_THE_TWIST_FREE_SECOND_PROJECTIVE_POTENTIAL_OF_THE_ONE_ORIGINAL_HORIZONTAL_SECTION_IS_A_SINGLE_ORBIT_FUNCTION_READ_IN_EV_H0E44174539_M114

/-! The signed finite switch is anchored on the positive side by the
actual pair slot, not by an independently chosen lapse or Ernst
scalar. The written true normal is the pullback of the one global
physical final normal, and the three columns come from equality of
the actual spacetime section germ, even in a restricted receiving room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
  PairedGeometry StationaryTransform StationaryRicci StationaryRotation
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem the_same_genuine_positive_finite_section_germ_reads_its_true_physical_conormal_and_both_scalars_of_its_canonical_Gauss_pair_slot
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (y : SpaceModel)
    (X : SpaceTimeModel→M) (j : SpaceModel→SpaceTimeModel)
    (B : ChartBilinear) (T η : SpaceTimeModel) (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Er : ℂ) (slot : ActualPairSlot) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let q := k.symm y
    let κ := fun z=>(σ z).val
    let m := κ q
    let F := κ∘k.symm
    let J := fderiv ℝ j y
    let G := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T₁ := D.a⁻¹ • H.T m
    let dt₀ : SpaceTimeModel→L[ℝ]ℝ := (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) m).comp L.toContinuousLinearMap
    let ν := L.symm η
    let G₀ := knActualOriginalSectionTransformedMetricCLM B T dt₀ (Complex.normSq ((1-Er)/2))
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffAt NativeSpaceModel CutModel ∞ k.symm y →
    ContDiffAt ℝ ∞ j y → ContMDiffAt STModel STModel ∞ X (j y) →
    m=X (j y) → F=ᶠ[𝓝 y] X∘j →
    L.toContinuousLinearMap=mfderiv STModel STModel X (j y) →
    (∀u v,B u v=H.g (X (j y)) (mfderiv STModel STModel X (j y) u) (mfderiv STModel STModel X (j y) v)) →
    mfderiv STModel STModel X (j y) T=D.a⁻¹ • H.T (X (j y)) →
    Er=knActualRawPhysicalMarkedErnst H D m → (1-Er)/2≠0 → 1+B T T≠0 →
    G m η η= -1 → (∀v : SpaceModel,G m η (mfderiv CutModel STModel κ q v)=0) →
    slot.n= -(G m η T₁) → slot.p= -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re →
    0<slot.n →
    (dt₀ T=1 ∧ ∀v,dt₀ (J v)=0) ∧
    (G₀ ν ν= -1 ∧ (∀v,G₀ ν (J v)=0) ∧ 0< -(G₀ ν T)) ∧
    slot.n= -(G₀ ν T) ∧ slot.p= -(knActualReducedErnstValueAt Er).re := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro q κ m F J G T₁ dt₀ ν G₀ ss sk sj sx eq ev dL raw tc er en qn nu no ln lp positive
  let W : SpaceModel→L[ℝ]SpaceModel := mfderiv NativeSpaceModel CutModel k.symm y
  have sκ : ContMDiff CutModel STModel ∞ κ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have fd₀ : mfderiv NativeSpaceModel STModel F y=(mfderiv CutModel STModel κ q).comp W :=
    mfderiv_comp y (sκ.contMDiffAt.mdifferentiableAt (by simp)) (sk.mdifferentiableAt (by simp))
  have jc : MDifferentiableAt NativeSpaceModel STModel j y :=
    (contMDiffAt_iff_contDiffAt.mpr sj).mdifferentiableAt (by simp)
  have je : mfderiv NativeSpaceModel STModel j y=J := by rw [mfderiv_eq_fderiv]
  have jh : HasMFDerivAt NativeSpaceModel STModel j y J := je ▸ jc.hasMFDerivAt
  have fd₁ : mfderiv NativeSpaceModel STModel F y=L.toContinuousLinearMap.comp J := by
    rw [dL]
    exact (((sx.mdifferentiableAt (by simp)).hasMFDerivAt.comp y jh).congr_of_eventuallyEq ev).mfderiv
  have cols (v : SpaceModel) : L (J v)=mfderiv CutModel STModel κ q (W v) :=
    congrArg (fun a : SpaceModel→L[ℝ]SpaceTimeModel=>a v) (fd₁.symm.trans fd₀)
  have dn : (1-knActualRawPhysicalMarkedErnst H D m)/2≠0 := er ▸ en
  obtain ⟨ct,cj,un,orth,lap,_⟩ :=
    the_same_actual_positive_finite_writer_keeps_the_original_final_normal_clock_and_true_Gauss_shift_on_its_three_graph_columns
      H D σ sec q X (j y) B T η L J W ss eq.symm dL raw tc cols dn qn nu no
  have metricRead : G₀=knActualOriginalSectionTransformedMetricCLM B T dt₀
      (Complex.normSq ((1-knActualRawPhysicalMarkedErnst H D m)/2)) :=
    congrArg (fun a : ℂ=>knActualOriginalSectionTransformedMetricCLM B T dt₀ (Complex.normSq ((1-a)/2))) er
  have normRead : G₀ ν ν= -1 := by
    rw [metricRead]
    exact un
  have orthRead (v : SpaceModel) : G₀ ν (J v)=0 := by
    rw [metricRead]
    exact orth v
  have lapseRead : -(G₀ ν T)= -(G m η T₁) := by
    rw [metricRead]
    exact lap
  have potential : knActualDiracSecondPotentialOnTheGenuineSection H D σ q=knActualReducedErnstValueAt Er := by
    rw [er]
    rfl
  rw [potential] at lp
  have l : slot.n= -(G₀ ν T) := ln.trans lapseRead.symm
  exact ⟨⟨ct,cj⟩,⟨normRead,orthRead,l ▸ positive⟩,l,lp⟩

#print axioms the_same_genuine_positive_finite_section_germ_reads_its_true_physical_conormal_and_both_scalars_of_its_canonical_Gauss_pair_slot
end
end EMClassification.Tod3.C30RSeatFlux
