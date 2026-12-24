import C30RSeatSpin.OriginalPhysicalTheSameScaledPrimitiveLimitsGiveTheActualUniformPositiveFinalHorizontalCylinderGramR3
import C30RTod5TheActualScaledAmbientMetricSuppliesItsOwnComposedTwoJetsAndTheFullInducedCurvatureR3
import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionRechartsItsSameMetricBothTwoFormsAndKillingShiftOntoEachTrueScaledEnd

/-! On the actual final maximal graph, the stationary section clock
annihilates all three graph columns. Its original transformed induced
metric is consequently the graph block of the clock-free rank form
computed from the same physical ambient writer, original Killing
vector and gauged Ernst field. The intrinsic scalar then uses the
already verified scaled ambient and third-height-jet estimate, not
an independently assumed scalar curvature or a second spatial metric. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Filter Function Set Matrix Tod4 RestHarmonic SpinClifford Recovery StationaryRicci ChartCovariance
  StationaryTransform
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "Y" => SpaceModel

def actualOriginalEndClockFreeWrittenAmbient (g : Cov2) (T : X→X) (U : X→ℂ) : Cov2 :=
  fun z=>Matrix.of (fun i j=>
    nativeOriginalEndCylinderRankForm (chartB g z) (T z) (Complex.normSq (U z)) (eAxis i) (eAxis j))

private theorem native_end_space_axis_in_the_literal_time_space_repack (i : Ix3) :
    actualAxisRepack (eAxis i.succ)=(0,endUnitAxis i) := by
  apply Prod.ext
  · change (eAxis i.succ) 0=0
    simp [eAxis,Fin.succ_ne_zero,Ne.symm]
  · ext j
    change (eAxis i.succ) j.succ=(endUnitAxis i) j
    simp [eAxis,endUnitAxis,eq_comm]

private theorem native_end_sheared_block_is_the_same_three_literal_graph_columns
    (g : Cov2) (T : X→X) (U : X→ℂ) (u : Y→ℝ) (x : Y) (du : DifferentiableAt ℝ u x) :
    let z := actualGraphTiltedRepackImmersion u x
    let V := fun i : Ix3=>fderiv ℝ (actualGraphTiltedRepackImmersion u) x (endUnitAxis i)
    c30rTod5NativeScaledInducedMetric (actualOriginalEndClockFreeWrittenAmbient g T U) u x=
      nativeOriginalEndSameScaledGram (g z,T z,V,U z) := by
  intro z V
  have column (i : Ix3) : V i=(normCutSpatialPartial u x i) • eAxis 0+eAxis i.succ := by
    change fderiv ℝ (actualGraphTiltedRepackImmersion u) x (endUnitAxis i)=_
    rw [actualGraph_same_tilted_repack_immersion_true_differential u x (endUnitAxis i) du]
    apply actualAxisRepack.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,map_add,map_smul,actual_axisRepack_axis0,
      native_end_space_axis_in_the_literal_time_space_repack]
    simp [normCutSpatialPartial]
  ext i j
  change actualFillingAdaptedSpatialMetric
    (actualFillingGraphShearedMetric (actualOriginalEndClockFreeWrittenAmbient g T U z)
      (fun k=>normCutSpatialPartial u x k)) i j=_
  rw [c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms]
  let R := nativeOriginalEndCylinderRankForm (chartB g z) (T z) (Complex.normSq (U z))
  let p := fun k=>normCutSpatialPartial u x k
  change R (eAxis i.succ) (eAxis j.succ)+R (eAxis i.succ) (eAxis 0)*p j+
    R (eAxis 0) (eAxis j.succ)*p i+R (eAxis 0) (eAxis 0)*p i*p j=R (V i) (V j)
  rw [column i,column j]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace X M] [ChartedSpace Y S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 3200000 in
theorem the_same_literal_final_graph_has_its_intrinsic_scalar_bound_from_its_actual_clock_free_end_metric_and_third_height_jets
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (s : Y→M) (write : X→M) (t : X→X) (u : Y→ℝ) (O : Set Y) (V : Set X)
    (Oo : IsOpen O) (Vo : IsOpen V) :
    letI : ChartedSpace Y (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let im := actualGraphTiltedRepackImmersion u
    let U := fun z=>(1-knActualRawPhysicalMarkedErnst H D (write z))/2
    let G := actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull write H.g) t U
    let h := restMassActualNativeSpatialSectionPull s (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ)
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    ContDiffOn ℝ ∞ u O → ContMDiffOn NativeSpaceModel STModel ∞ s O →
    ContMDiffOn NativeSpaceTimeModel STModel ∞ write V →
    MapsTo im O V → EqOn s (write ∘ im) O →
    (∀x∈O,∃q,s x=(σ q).val) →
    (∀z∈V,mfderiv NativeSpaceTimeModel STModel write z (t z)=D.a⁻¹ • H.T (write z)) →
    (∀x∈O,U (im x)≠0 ∧ 1+H.g (s x) (D.a⁻¹ • H.T (s x)) (D.a⁻¹ • H.T (s x))≠0) →
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) V) →
    ∀ (C L S₀ p₀ : ℝ),0≤C→0≤L→0≤S₀→0<p₀→
    (∀z∈V,∀ i j,let g:=fun w=>G w i j;
      |g z|≤C ∧ ‖fderiv ℝ g z‖≤C ∧ ‖fderiv ℝ (fderiv ℝ g) z‖≤C) →
    (∀x∈O,∀i,let d:=fun y=>normCutSpatialPartial u y i;
      |d x|≤L ∧ (∀j,|normCutSpatialPartial d x j|≤L) ∧
      ∀j k,|fderiv ℝ (fun y=>normCutSpatialPartial d y j) x (endUnitAxis k)|≤L) →
    (∀x∈O,let m:=G (im x);
      IsUnit m.det ∧ m.transpose=m ∧ (∀i j,|m⁻¹ i j|≤S₀) ∧
      p₀≤ -((actualFillingGraphShearedMetric m (fun i=>normCutSpatialPartial u x i))⁻¹) 0 0) →
    (∀x∈O,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) →
    EqOn h (c30rTod5NativeScaledInducedMetric G u) O ∧
      ∃K≥0,∀x∈O,|actualNativeFullScalarCurvature h x|≤K := by
  letI : ChartedSpace Y (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro im U G h sec σs us ss ws map events onSection tv denominators Gs C L S₀ p₀ Cn Ln Sn pp Gjets uj ambient pos
  have ud (x : Y) (hx : x∈O) : DifferentiableAt ℝ u x :=
    ((us.contDiffAt (Oo.mem_nhds hx))).differentiableAt (by simp)
  have pS : ContDiffOn ℝ ∞ im O :=
    actualAxisRepack.symm.toContinuousLinearMap.contDiff.comp_contDiffOn (us.prodMk contDiffOn_id)
  have exactMetric : EqOn h (c30rTod5NativeScaledInducedMetric G u) O := by
    intro x hx
    have g : s=ᶠ[𝓝 x]write ∘ im := (Oo.eventually_mem hx).mono events
    have secg : ∀ᶠ y in 𝓝 x,∃q,s y=(σ q).val := (Oo.eventually_mem hx).mono onSection
    let z := im x
    let L₀ := fderiv ℝ im x
    let V₀ := fun i : Ix3=>L₀ (endUnitAxis i)
    have ms := (ss.contMDiffAt (Oo.mem_nhds hx)).mdifferentiableAt (by simp)
    have mw := (ws.contMDiffAt (Vo.mem_nhds (map hx))).mdifferentiableAt (by simp)
    have mid : DifferentiableAt ℝ im x := ((pS.contDiffAt (Oo.mem_nhds hx))).differentiableAt (by simp)
    have same : write z=s x := (events hx).symm
    have tangent (i : Ix3) : mfderiv NativeSpaceTimeModel STModel write z (V₀ i)=
        mfderiv NativeSpaceModel STModel s x (endUnitAxis i) := by
      rw [g.mfderiv_eq (I:=NativeSpaceModel) (I':=STModel),
        mfderiv_comp x mw mid.mdifferentiableAt,mfderiv_eq_fderiv]
      rfl
    have tm : mfderiv NativeSpaceTimeModel STModel write z (t z)=D.a⁻¹ • H.T (s x) := by
      rw [←same]
      exact tv z (map hx)
    have nz : (1-knActualRawPhysicalMarkedErnst H D (s x))/2≠0 :=
      same ▸ (denominators x hx).1
    have geometric := the_same_actual_written_scaled_final_section_metric_is_its_original_native_clock_free_rank_Gram
      D σ s x write z (t z) V₀ sec σs ms secg same tm tangent nz (denominators x hx).2
    have graph := native_end_sheared_block_is_the_same_three_literal_graph_columns
      (restMassActualNativeSpacetimeTensorPull write H.g) t U u x (ud x hx)
    change h x=nativeOriginalEndSameScaledGram
      (restMassActualNativeSpacetimeTensorPull write H.g z,t z,V₀,(1-knActualRawPhysicalMarkedErnst H D (s x))/2) at geometric
    have Ueq : U z=(1-knActualRawPhysicalMarkedErnst H D (s x))/2 := by
      change (1-knActualRawPhysicalMarkedErnst H D (write z))/2=_
      rw [same]
    rw [←Ueq] at geometric
    exact geometric.trans graph.symm
  have sp : ∀x∈O,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (c30rTod5NativeScaledInducedMetric G u x) v := by
    intro x hx v hv
    rw [←exactMetric hx]
    exact pos x hx v hv
  obtain ⟨K,Kp,estimate⟩:=c30rTod5_the_same_actual_scaled_metric_and_its_uncomposed_room_jets_control_the_true_intrinsic_graph_scalar
    G u O V Oo Vo us Gs map C L S₀ p₀ Cn Ln Sn pp Gjets uj ambient sp
  refine ⟨exactMetric,K,Kp,?_⟩
  intro x hx
  rw [actual_native_scalar_curvature_on_same_germ ((Oo.eventually_mem hx).mono exactMetric)]
  exact estimate x hx

#print axioms the_same_literal_final_graph_has_its_intrinsic_scalar_bound_from_its_actual_clock_free_end_metric_and_third_height_jets
end
end EMClassification.Tod3.C30RSeatFlux
