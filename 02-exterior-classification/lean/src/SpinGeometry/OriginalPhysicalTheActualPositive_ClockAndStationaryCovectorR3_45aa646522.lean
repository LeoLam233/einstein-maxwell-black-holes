import C30RSeatSpin.OriginalPhysicalTheActualPositiveWriterReadsTheWholeGlobalSharpMetricWithItsSamePulledSectionClockR2
import C30RSeatSpin.OriginalPhysicalTheTrueFinalFiniteTangentCarriesTheSameClockFreeRankAndItsLiteralOriginalShiftCovector
import _native_ldh_flux_15.C30RSeatFluxActualGraphClock

/-! The normal in a genuine positive finite writing is the pullback
of the selected original final section normal by the actual four
derivative. For that same three-column graph the original clock
annihilates every tangent and the measured stationary covector
is the true clocked one, not the clock-free ambient pairing. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 SpinClifford RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform StationaryRotation
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M] [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

set_option maxRecDepth 6300 in
theorem the_same_actual_positive_finite_writer_keeps_the_original_final_normal_clock_and_true_Gauss_shift_on_its_three_graph_columns
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (q : OrbitSpace H.flow H.outside)
    (X : SpaceTimeModel→M) (z : SpaceTimeModel) (B : ChartBilinear) (T ν : SpaceTimeModel)
    (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (J : SpaceModel→L[ℝ]SpaceTimeModel)
    (W : SpaceModel→L[ℝ]SpaceModel) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun p=>(σ p).val
    let x := κ q
    let Dσ := mfderiv CutModel STModel κ q
    let T₁ := D.a⁻¹ • H.T x
    let U := (1-knActualRawPhysicalMarkedErnst H D x)/2
    let dt : SpaceTimeModel→L[ℝ]ℝ := mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let dt₀ : SpaceTimeModel→L[ℝ]ℝ := dt.comp L.toContinuousLinearMap
    let G := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ x
    let G₀ := knActualOriginalSectionTransformedMetricCLM B T dt₀ (Complex.normSq U)
    let n := L.symm ν
    ContMDiff CutModel STModel ∞ σ →
    X z=x → L.toContinuousLinearMap=mfderiv STModel STModel X z →
    (∀u v,B u v=H.g (X z) (mfderiv STModel STModel X z u) (mfderiv STModel STModel X z v)) →
    mfderiv STModel STModel X z T=D.a⁻¹ • H.T (X z) →
    (∀v,L (J v)=Dσ (W v)) →
    U≠0 → 1+B T T≠0 →
    G ν ν= -1 → (∀v : SpaceModel,G ν (Dσ v)=0) →
    dt₀ T=1 ∧ (∀v,dt₀ (J v)=0) ∧
    G₀ n n= -1 ∧ (∀v,G₀ n (J v)=0) ∧
    -(G₀ n T)= -(G ν T₁) ∧
    ∀v,G T₁ (Dσ (W v))=B T (J v)/(1+B T T) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ x Dσ T₁ U dt dt₀ G G₀ n smooth eq dx rawGauge rawClock jp un qn nut per
  have gp (u v : SpaceTimeModel) : B u v=H.g x (L u) (L v) := by
    have a := rawGauge u v
    change B u v=H.g (X z) (mfderiv STModel STModel X z u) (mfderiv STModel STModel X z v) at a
    rw [←dx,eq] at a
    exact a
  have tp : L T=T₁ := by
    have a := rawClock
    rw [←dx,eq] at a
    exact a
  obtain ⟨_,u,flat⟩ :=
    from_the_original_ADM_clock_and_true_smooth_section_alone_its_tangent_time_rows_and_Killing_time_row_are_exact
      H D σ sec smooth q
  have ct : dt₀ T=1 := by
    change dt (L T)=1
    rw [tp]
    exact u
  have ca (v : SpaceModel) : dt₀ (J v)=0 := by
    change dt (L (J v))=0
    rw [jp v]
    exact flat (W v)
  have pull (a b : SpaceTimeModel) : G (L a) (L b)=G₀ a b := by
    change knActualOriginalSectionTransformedMetricCLM (H.g x) T₁ dt
      (Complex.normSq (chiAngle U (Real.pi/2))) (L a) (L b)=_
    have chi : chiAngle U (Real.pi/2)=U := by
      change U+(↑(Real.cos (Real.pi/2)) : ℂ)*(1-U)=U
      rw [Real.cos_pi_div_two,Complex.ofReal_zero,zero_mul,add_zero]
    rw [chi]
    exact ((the_true_stationary_rank_metric_intertwines_an_actual_physical_spacetime_differential_with_the_same_clock_and_primitive
      B (H.g x) T T₁ L.toContinuousLinearMap dt (Complex.normSq U) gp tp).2 a b).symm
  have nn : L n=ν := L.apply_symm_apply ν
  have sy (a b : SpaceTimeModel) : B a b=B b a := by
    rw [gp a b,gp b a]
    exact H.norm_original_g_is_symmetric_at_physical_tangents x (L a) (L b)
  refine ⟨ct,ca,?_,?_,?_,?_⟩
  · have h := (pull n n).symm
    rwa [nn,nut] at h
  · intro v
    have h := (pull n (J v)).symm
    rwa [nn,jp v,per (W v)] at h
  · rw [←pull n T,nn,tp]
  · intro v
    have h :=
      the_actual_final_section_tangent_reads_both_the_true_clock_free_rank_and_the_literally_same_stationary_covector
        B T dt₀ (Complex.normSq U) (Complex.normSq_pos.mpr un).ne' qn ct sy (J v) (ca v)
    exact (congrArg (G T₁) (jp v).symm).trans ((congrArg (fun w : SpaceTimeModel => G w (L (J v))) tp.symm).trans
      ((pull T (J v)).trans h.2))

#print axioms the_same_actual_positive_finite_writer_keeps_the_original_final_normal_clock_and_true_Gauss_shift_on_its_three_graph_columns
end
end EMClassification.Tod3.C30RSeatFlux
