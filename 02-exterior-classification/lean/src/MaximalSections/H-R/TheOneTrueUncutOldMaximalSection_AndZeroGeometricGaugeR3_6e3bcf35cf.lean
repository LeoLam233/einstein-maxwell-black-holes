import C30RTod5TheActualTimeShearOfAnAdaptedOldMaximalRoofTransportsItsSameUnitNormalFirstJetAndGeometricGaugeR3
import C30RTod5TheSameUncutOldMaximalLimitPaysItsActualAdaptedNormalDivergenceInEveryRealSpatialChartAndEveryPositivePhysicalClock
import C30RTod5TheActualOldAdaptedHorizontalRoofReadsItsOwnNormalDivergenceAsTheTrueGeometricMaximalGaugeR2
import C30RTod5TheSamePhysicalOldSectionUnderItsActualHarmonicLogRatioReceiverKeepsBothTheLiteralEventAndSmallHeightR4
import C30RTod5TheActualHarmonicLogProductIsTheTrueSpatialRechartOfTheSameOriginalSectionAtItsExactPositiveClockScaleR2
import integration_tod3.RestActualNativeLocalMaximalProduction

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem slice_repack (t:ℝ)(x:V):
    restTimeWrittenSlice t x=actualAxisRepack.symm (t,x):=by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact (rest_time_written_slice_reads t x 0).1
  · exact (rest_time_written_slice_reads t x j).2

private theorem native_shear_fixes_time (v:V→ℝ)(z:E)
    (dv:DifferentiableAt ℝ v (restActualGraphProjection z)):
    fderiv ℝ (restActualGraphTimeShear v) z (eAxis 0)=eAxis 0:=by
  let L: E→L[ℝ]ℝ := (fderiv ℝ v (restActualGraphProjection z)).comp restActualGraphProjection
  have d : HasFDerivAt (restActualGraphTimeShear v)
      (ContinuousLinearMap.id ℝ E+L.smulRight (eAxis 0)) z :=
    (hasFDerivAt_id z).add ((dv.hasFDerivAt.comp z restActualGraphProjection.hasFDerivAt).smul_const (eAxis 0))
  rw [d.fderiv]
  simp [L,rest_actual_graph_projection_axis0]

private theorem true_metric_germ_maximal (G B:Cov2)(j n:V→E)(x:V)
    (same:G=ᶠ[𝓝 (j x)]B):
    actualGraphImmersionMaximalGauge G j n x=actualGraphImmersionMaximalGauge B j n x:=by
  let z:=j x
  have value:G z=B z:=same.eq_of_nhds
  have pp (i k l:Ix4):
      chartPartial (fun y=>G y i k) z l=chartPartial (fun y=>B y i k) z l:=by
    have e:(fun y=>G y i k)=ᶠ[𝓝 z](fun y=>B y i k):=
      same.mono (fun y Y=>congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i k) Y)
    unfold chartPartial
    rw [e.fderiv_eq]
  have christ (a i k:Ix4):christoffel G z a i k=christoffel B z a i k:=by
    unfold christoffel
    simp only [value,pp]
  have conn:chartGamma G (j x)=chartGamma B (j x):=by
    change chartGamma G z=chartGamma B z
    unfold chartGamma
    simp only [christ]
  have val:chartB G (j x)=chartB B (j x):=by unfold chartB;rw [show G (j x)=B (j x) from value]
  have hEq:actualGraphImmersionNativeH G j x=actualGraphImmersionNativeH B j x:=by
    ext i k
    change chartB G (j x) (fderiv ℝ j x (endUnitAxis i)) (fderiv ℝ j x (endUnitAxis k))=_
    rw [val]
    rfl
  simp only [actualGraphImmersionMaximalGauge,hEq,actualGraphImmersionNativeK,
    actualGraphImmersionNativeKField,immersionSecond,val,conn]

/-- The graph used on the true harmonic logarithmic rectangle is the
original old maximal section. The real clock rescaling, physical
matrix normalization and graph shear produce its actual future unit
normal and preserve its geometric zero mean curvature. -/
theorem c30rTod5_the_same_uncut_old_section_pays_its_own_true_maximal_harmonic_log_roof_and_its_measured_future_normal
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q V)(r:ℝ)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (u:Q→ℝ)(q:V)(ε:ℝ)(ep:0<ε):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let O:=c30rTod5HarmonicComparisonOpenSpatialBox
    let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
    let h:=fun x:V=>N.a*u (k.symm (actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver
      (actualAxisRepack.symm (0,x)))))/ε
    let G:=c30rTod5HarmonicLogWrittenMetric
      (fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualGraphOuterDilation q ε y)))
    let j:=actualGraphTiltedRepackImmersion h
    ContMDiff CutModel RModel ∞ u →
    (∀p:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H u p)) →
    (∀z∈W,r<‖actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z)‖) →
    (∀x∈O,|h x|≤1) →
    (∀i l,ContDiffOn ℝ ∞ (fun z=>G z i l) W) →
    (∀z∈W,(G z).det<0) → (∀z∈W,(G z).transpose=G z) →
    ∃n:V→E,ContDiffOn ℝ ∞ n O ∧
      ∀x∈O,chartB G (j x) (n x) (n x)= -1 ∧
        (∀w,chartB G (j x) (n x) (fderiv ℝ j x w)=0) ∧
        actualGraphImmersionMaximalGauge G j n x=0 ∧ chartB G (j x) (n x) (eAxis 0)<0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro O W h G j uc law far height GS gd sym
  obtain ⟨_,_,_,Wo,Oo,_,_,jW⟩:=
    c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph h height
  have Wr(z:E)(Z:z∈W):0<axisRead 1 z:=(Real.exp_pos _).trans Z.2.1.1
  obtain ⟨e,cp,_,_,ecoord,eC,eI,event⟩:=
    c30rTod5_the_same_old_logarithmic_comparison_writer_is_the_original_product_in_one_true_spatial_rechart_with_its_actual_positive_clock
      N k eAF r AF T Tread q ε ep W Wo Wr far
  let c:=N.a⁻¹*ε
  let W₀:=restActualGraphProjection ⁻¹' e.target
  let B₀:=fun z=>(restMassActualProductChartRead N.product e c z).val
  let B:=restMassActualNativeSpacetimeTensorPull B₀ H.g
  let A:=restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead (restMassActualOriginalGraphGlobalProduct N.product u) e c z).val) H.g
  obtain ⟨W₀o,As,Aeq,Ad,Ap,zero⟩:=
    c30rTod5_every_true_rechart_and_positive_rescaling_of_the_same_original_old_maximal_limit_pays_its_actual_adapted_normal_divergence
      N Qe u e c cp uc law eC eI
  let v:=fun x:V=>c⁻¹*u (e.symm x)
  let ψ:=restActualGraphTimeShear v
  have vh(x:V):v x=h x:=by
    change (N.a⁻¹*ε)⁻¹*u (e.symm x)=_
    rw [ecoord]
    change (N.a⁻¹*ε)⁻¹*u (k.symm (actualGraphOuterDilation q ε
      (c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,x)))))=_
    dsimp only [h]
    rw [_root_.mul_inv_rev,inv_inv]
    ring
  have yC:ContMDiffOn NativeSpaceModel RModel ∞ (u∘e.symm) e.target:=
    (uc.contMDiffOn (s:=Set.univ)).comp eI (fun _ _=>Set.mem_univ _)
  have vC:ContDiffOn ℝ ∞ v e.target:=contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp yC)
  have ψs:ContDiffOn ℝ ∞ ψ W₀:=rest_actual_graph_time_shear_smooth v e.target vC
  let D:=W₀∩ψ ⁻¹' W
  have Do:IsOpen D:=ψs.continuousOn.isOpen_inter_preimage W₀o Wo
  have shear:EqOn A (actualCoordinatePull ψ B) W₀:=
    (rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice
      N.product u e c cp.ne' uc N.productSmooth eI H.g).1.symm
  let X:=fun w:E=>(restMassActualProductChartRead N.product k N.a⁻¹
    (actualAxisRepack.symm (0,q)+ε • c30rTod5HarmonicLogRatioShape w)).val
  have metric:∀z∈W,G z=ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull X H.g z:=by
    intro z Z
    exact ((c30rTod5_the_matched_old_ADM_product_reads_its_true_centered_log_metric_and_clock_throughout_one_actual_four_dimensional_buffer
      N k eAF r AF T Tread q ε ep W Wo Wr far).2 z Z).2.2.2
  have Bscale:EqOn B (fun z=>ε^2 • G z) W:=by
    intro z Z
    have eq:B₀=ᶠ[𝓝 z]X:=(Wo.eventually_mem Z).mono
      (fun w Z=>congrArg Subtype.val (event w Z).2)
    have pull:B z=restMassActualNativeSpacetimeTensorPull X H.g z:=by
      unfold B restMassActualNativeSpacetimeTensorPull
      have dd:mfderiv NativeSpaceTimeModel STModel B₀ z=mfderiv NativeSpaceTimeModel STModel X z:=by
        apply ContinuousLinearMap.ext
        intro v
        exact congrArg (fun D:E→L[ℝ]E=>D v) (eq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel))
      rw [eq.eq_of_nhds,dd]
    change B z=ε^2 • G z
    rw [pull,metric z Z,smul_smul,show ε^2*ε⁻¹^2=1 by field_simp [ep.ne'],one_smul]
  have Bs:∀i l,ContDiffOn ℝ ∞ (fun z=>B z i l) W:=by
    intro i l
    have s:ContDiffOn ℝ ∞ (fun z=>ε^2*G z i l) W:=contDiffOn_const.mul (GS i l)
    apply s.congr
    intro z Z
    have b:B z=ε^2 • G z:=Bscale Z
    rw [b,Matrix.smul_apply,smul_eq_mul]
  have Bd(z:E)(Z:z∈W):(B z).det≠0:=by
    rw [Bscale Z,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ep.ne')) (gd z Z).ne
  have Bsym(z:E)(Z:z∈W):(B z).transpose=B z:=by
    rw [Bscale Z,Matrix.transpose_smul,sym z Z]
  have gSame:EqOn (fun z:E=>ε⁻¹^2 • B z) G W:=by
    intro z Z
    change ε⁻¹^2 • B z=G z
    have b:B z=ε^2 • G z:=Bscale Z
    rw [b,smul_smul,show ε⁻¹^2*ε^2=1 by field_simp [ep.ne'],one_smul]
  have jEq(x:V):j x=ψ (restTimeWrittenSlice 0 x):=by
    unfold ψ
    rw [rest_actual_graph_time_shear_really_translates,zero_add,vh,slice_repack] <;> rfl
  have xE(x:V)(Y:x∈O):x∈e.target:=by
    have p:(restActualGraphProjection (j x))∈e.target:=(event (j x) (jW Y)).1
    change restActualGraphProjection (actualAxisRepack.symm (h x,x))∈e.target at p
    rw [←slice_repack,rest_actual_graph_projection_slice] at p
    exact p
  have jD:MapsTo (restTimeWrittenSlice 0) O D:=fun x Y=>
    ⟨by change restActualGraphProjection (restTimeWrittenSlice 0 x)∈e.target
        rw [rest_actual_graph_projection_slice]
        exact xE x Y,
      by change ψ (restTimeWrittenSlice 0 x)∈W; rw [←jEq x]; exact jW Y⟩
  obtain ⟨nS,ng⟩:=c30rTod5_the_actual_adapted_horizontal_old_section_with_zero_normal_divergence_has_its_same_smooth_future_normal_and_zero_geometric_gauge
    A O D Oo Do (fun i l=>(As i l).mono inter_subset_left)
    (fun z Z=>Ad z Z.1) (fun z _=>Aeq z) (fun z Z=>Ap z Z.1) jD (fun x Y=>zero x (xE x Y))
  have time(z:E)(Z:z∈D):fderiv ℝ ψ z (eAxis 0)=eAxis 0:=
    native_shear_fixes_time v z
      ((vC.contDiffAt (e.open_target.mem_nhds Z.1)).differentiableAt (by simp))
  let n₀:=restMassTrueGraphNormal A∘restTimeWrittenSlice 0
  let n:=fun x:V=>ε • fderiv ℝ ψ (restTimeWrittenSlice 0 x) (n₀ x)
  have out:=c30rTod5_the_actual_time_shear_and_positive_length_scale_keep_the_same_formerly_adapted_maximal_roof_with_its_genuine_normal
    A B ψ h n₀ O D W Oo Do Wo (ψs.mono inter_subset_left) (fun z Z=>Z.2)
    (fun i l=>(As i l).mono inter_subset_left) Bs (fun z Z=>(Ad z Z.1).ne) Bd
    (fun z _=>Aeq z) Bsym (shear.mono inter_subset_left) time ε ep jD (fun x _=>jEq x) nS ng
  refine ⟨n,out.1,?_⟩
  intro x Y
  have z:j x∈W:=jW Y
  have same:(fun z:E=>ε⁻¹^2 • B z)=ᶠ[𝓝 (j x)]G:=
    (Wo.eventually_mem z).mono (fun _ A=>gSame A)
  let B₁:=fun z:E=>ε⁻¹^2 • B z
  have val:chartB B₁ (j x)=chartB G (j x):=by
    unfold chartB
    rw [show B₁ (j x)=G (j x) from same.eq_of_nhds]
  have a:=out.2 x Y
  refine ⟨?_,?_,?_,?_⟩
  · have b:chartB B₁ (j x) (n x) (n x)= -1:=a.1
    exact val ▸ b
  · intro w
    have b:chartB B₁ (j x) (n x) (fderiv ℝ j x w)=0:=a.2.1 w
    exact val ▸ b
  · exact (true_metric_germ_maximal B₁ G j n x same).symm.trans a.2.2.1
  · have b:chartB B₁ (j x) (n x) (eAxis 0)<0:=a.2.2.2
    exact val ▸ b

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_uncut_old_section_pays_its_own_true_maximal_harmonic_log_roof_and_its_measured_future_normal
