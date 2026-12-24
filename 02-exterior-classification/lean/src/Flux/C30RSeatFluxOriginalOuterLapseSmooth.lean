import Mathlib.Analysis.SpecialFunctions.Sqrt
import _native_ldh_flux_15.C30RSeatFluxHarmonicMatch

/-! On the literal original ADM mark, the outgoing optical height is
smooth and positive. The numerator is the original stationary metric,
while the very same selected physical chamber gives the denominator's
germ, smoothness, and nonvanishing. No sloping-graph estimate is used. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Recover the potential mark on the already designated ADM chart,
instead of replacing the chart by a second existential choice. -/
theorem the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {R₀:ℝ} (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (rad:D.productRadius≤R₀) (target:k.target={y|R₀<‖y‖})
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    JointOriginalHarmonicMark H D R₀ k := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ks ki
  refine ⟨target,ks,ki,?_⟩
  intro σ sec y hy
  have fy:D.productRadius<‖y‖:=rad.trans_lt (by simpa only [target,mem_setOf_eq] using hy)
  obtain ⟨_,amount,ernst⟩:=kn_actual_the_same_raw_time_normalized_electric_magnetic_pair_and_genuine_Ernst_are_registered_on_the_original_harmonic_tail_before_selecting_the_charge_phase H τ D y fy
  rw [←cut y hy] at amount ernst
  let q:=k.symm y
  let v:=σ q
  let w:=D.product.symm v
  have hw:D.product (w.1,w.2)=v:=D.product.apply_symm_apply v
  have oq:q=w.2:=by rw [←sec q];change H.actualOrbitProjection v=w.2;rw [←hw,D.orbit]
  have evt:v.val=H.flow.eval w.1 (D.product (0,w.2)).val:=hw ▸ D.flow w.1 w.2
  have er:knActualRawPhysicalMarkedErnst H D (D.product (0,q)).val=knActualRawPhysicalMarkedErnst H D v.val:=by
    rw [oq,evt,kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D _ (D.product (0,w.2)).property]
  have co:knActualOriginalCoulombPotentialAt H D (D.product (0,q)).val=knActualOriginalCoulombPotentialAt H D v.val:=by
    have em:=D.potentialsStationary _ (D.product (0,w.2)).property w.1
    rw [oq,evt];simp [knActualOriginalCoulombPotentialAt,em.1,em.2]
  exact ⟨ernst.trans er,amount.trans co⟩

theorem the_same_original_ADM_mark_and_Gauss_chambers_give_smooth_positive_optical_height_on_the_entire_actual_tail
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q))
    {R₀:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k) (cofinal:D.productRadius≤R₀):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun y=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ y)
    let L:=fun y=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y) 0 0/Complex.normSq (actualWeakErnstU E₀ y))
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    ContDiffOn ℝ ∞ L k.target ∧ ∀y∈k.target,0<L y := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ψ E₀ L ce
  have hs (t:ℝ):ContDiff ℝ ∞ (restTimeWrittenSlice t):=contDiff_const.add restSpatialToSpaceTime.contDiff
  have smooth (y:SpaceModel) (hy:y∈k.target): ContDiffAt ℝ ∞ L y ∧ 0<L y := by
    let q:=k.symm y
    let e:=C.chart q
    let α:=D.a⁻¹
    let src:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ src
    let U:=originalU Er
    let z:=restTimeWrittenSlice 0 (e q)
    let I:=fun a:SpaceModel=>restTimeWrittenSlice 0 (e (k.symm a))
    let U₀:=actualWeakErnstU E₀
    obtain ⟨P,_,read,inside,rot,safe,_,_,_,_,_,_⟩:=book q
    have qt:q∈e.source:=C.memSource q
    have kz:ContMDiffAt NativeSpaceModel CutModel ∞ k.symm y:=
      (mark.2.2.1 y hy).contMDiffAt (k.open_target.mem_nhds hy)
    have FAt:ContMDiffAt NativeSpaceModel NativeSpaceModel ∞ (e∘k.symm) y:=
      ((ce q q qt).contMDiffAt (e.open_source.mem_nhds qt)).comp y kz
    have Ic:ContDiffAt ℝ ∞ I y:=(hs 0).contDiffAt.comp y (contMDiffAt_iff_contDiffAt.mp FAt)
    have er:ContDiffAt ℝ ∞ U z:=
      (actual_originalU_smooth_on P.dom Er rot.ernst.ernstSmooth).contDiffAt (rot.ernst.isOpen.mem_nhds inside)
    have un:U z≠0:=
      actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator _ _ _ _ _ _ rot z inside (safe z inside)
    have germ:(fun a=>Er (I a))=ᶠ[𝓝 y] E₀:=
      (a_true_selected_affine_room_carries_the_correct_ADM_Ernst_and_Maxwell_pullback_germs_on_every_overlap
       H D mark σ sec e y hy qt (Complex.mk (Real.cos θ) (Real.sin θ)) P read).1
    have ug:U₀=ᶠ[𝓝 y] (U∘I):=
      germ.symm.mono (fun a h=>congrArg (fun x:ℂ=>(1-x)/2) h)
    have uc:ContDiffAt ℝ ∞ U₀ y:=(er.comp y Ic).congr_of_eventuallyEq ug
    have u0:U₀ y≠0:=by rw [ug.eq_of_nhds];exact un
    have a:ContDiffAt ℝ ∞ (fun x=> (U₀ x).re) y:=Complex.reCLM.contDiff.contDiffAt.comp y uc
    have b₁:ContDiffAt ℝ ∞ (fun x=> (U₀ x).im) y:=Complex.imCLM.contDiff.contDiffAt.comp y uc
    have ds:ContDiffAt ℝ ∞ (fun x=>Complex.normSq (U₀ x)) y:=by
      change ContDiffAt ℝ ∞ (fun x=> (U₀ x).re*(U₀ x).re+(U₀ x).im*(U₀ x).im) y
      exact (a.mul a).add (b₁.mul b₁)
    have p: D.productRadius<‖y‖:=cofinal.trans_lt (by simpa only [mark.1,mem_setOf_eq] using hy)
    let A:=D.A.toPhysicalChart
    let w:=restTimeWrittenSlice τ
    have wy:w y∈D.V:=(D.simultaneousCut y p).1
    have m:ContDiffAt ℝ ∞ (fun x=> -A.metric (w x) 0 0) y:=
      (((A.metricSmooth 0 0 (w y) wy).contDiffAt (A.isOpen.mem_nhds wy)).comp y (hs τ).contDiffAt).neg
    have dp:0<Complex.normSq (U₀ y):=Complex.normSq_pos.mpr u0
    have ratio:0< -A.metric (w y) 0 0/Complex.normSq (U₀ y):=div_pos (neg_pos.mpr (A.timelike _ wy)) dp
    have sc:ContDiffAt ℝ ∞ (fun x=> -A.metric (w x) 0 0/Complex.normSq (U₀ x)) y:=m.div ds dp.ne'
    exact ⟨(Real.contDiffAt_sqrt ratio.ne').comp y sc,Real.sqrt_pos.2 ratio⟩
  exact ⟨fun y hy=>(smooth y hy).1.contDiffWithinAt, fun y hy=>(smooth y hy).2⟩

#print axioms the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart
#print axioms the_same_original_ADM_mark_and_Gauss_chambers_give_smooth_positive_optical_height_on_the_entire_actual_tail
end
end EMClassification.Tod3.C30RSeatFlux
