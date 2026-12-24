import C30RTod5TheVerySameMatchedHarmonicProductWritesTheActualFarMetricAndPhysicalTimeOnItsOriginalLogRatioBufferR3
import C30RTod5OneLiteralHarmonicLogComparisonRectangleAndItsWholePhysicalGraphStayInsideTheSameCartesianReceivingBuffer

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

local notation "Q" => OrbitSpace H.flow H.outside

/-- The logarithmic-ratio height is a re-expression of the very
same true ADM graph. Both the end reader and the stationary event
are literal, and the normalized height gets the linear smallness
from the original bounded height without any slope input. -/
theorem c30rTod5_the_actual_old_harmonic_log_graph_is_the_same_original_stationary_section_at_every_point_of_the_true_comparison_buffer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(k:OpenPartialHomeomorph Q V)
    (r:ℝ)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e r)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (u:Q→ℝ)(uS:letI:=H.actualOrbitChartedSpace;ContMDiff CutModel RModel ∞ u)
    (q:V)(ε:ℝ)(ep:0<ε)
    (far:∀z∈c30rTod5HarmonicComparisonOpenSpacetimeBox,r<‖actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z)‖)
    (B:ℝ)(Bp:0≤B)
    (H₀:∀ x∈c30rTod5HarmonicComparisonOpenSpatialBox,
      |u (k.symm (actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver
        (actualAxisRepack.symm (0,x)))))|≤B)
    (small:N.a*B≤ε):
    let U:=c30rTod5HarmonicComparisonOpenSpatialBox
    let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
    let y:=fun x:V=>actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,x)))
    let h:=fun x:V=>N.a*u (k.symm (y x))/ε
    let F:=fun w:E=>actualAxisRepack.symm (0,q)+ε • c30rTod5HarmonicLogRatioShape w
    let X:=fun w:E=>restMassActualProductChartRead N.product k N.a⁻¹ (F w)
    let j:=actualGraphTiltedRepackImmersion h
    ContDiffOn ℝ ∞ h U ∧ (∀x∈U,|h x|≤1) ∧ MapsTo j U W ∧
    ∀x∈U,y x∈k.target ∧ X (j x)=N.product (u (k.symm (y x)),k.symm (y x)):=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  intro U W y h F X j
  have hs(x:V)(X:x∈U):|h x|≤1:=by
    change |N.a*u (k.symm (y x))/ε|≤1
    rw [abs_div,abs_mul,abs_of_pos N.a0,abs_of_pos ep]
    exact (div_le_iff₀ ep).mpr (by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left (H₀ x X) N.a0.le).trans small)
  obtain ⟨_,_,_,Wo,Uo,_,_,maps⟩:=
    c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph h hs
  let sec:=fun x:V=>actualAxisRepack.symm ((0:ℝ),x)
  have secS:ContDiff ℝ ∞ sec:=actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have secW:MapsTo sec U W:=by
    intro x X
    change (0:ℝ)∈Ioo (-2:ℝ) 2 ∧ x 0∈Ioo (Real.exp (-18)) (Real.exp 18)∧x 1∈Ioo (-18:ℝ) 18∧x 2∈Ioo (-18:ℝ) 18
    exact ⟨by constructor <;> norm_num,X⟩
  have Wr(z:E)(Z:z∈W):0<axisRead 1 z:=(Real.exp_pos _).trans Z.2.1.1
  have Wread:=(c30rTod5_the_matched_old_ADM_product_reads_its_true_centered_log_metric_and_clock_throughout_one_actual_four_dimensional_buffer
    N k e r AF T Tread q ε ep W Wo Wr far).2
  have yy:MapsTo y U k.target:=fun x X=>(Wread (sec x) (secW X)).1
  obtain ⟨R,Rr,RP,RD,kt,ks,kS,ki,cut⟩:=AF
  have ζS:ContDiffOn ℝ ∞ c30rTod5HarmonicLogSpatialReceiver {z:E|0<axisRead 1 z}:=
    (c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape
      (eAxis 1) (by simp [axisRead,eAxis])).2.1
  have YS:ContDiffOn ℝ ∞ y U:=
    contDiffOn_const.add ((ζS.comp secS.contDiffOn (fun x hx=>Wr _ (secW hx))).const_smul ε)
  have KS:ContMDiffOn CutModel CutModel ∞ (k.symm∘y) U:=ki.comp YS.contMDiffOn yy
  have US:ContDiffOn ℝ ∞ (fun x=>u (k.symm (y x))) U:=
    (uS.comp_contMDiffOn KS).contDiffOn
  have hS:ContDiffOn ℝ ∞ h U:=(contDiffOn_const.mul US).div_const ε
  refine ⟨hS,hs,maps,?_⟩
  intro x XU
  have WJ:j x∈W:=maps XU
  have sameAngles:c30rTod5HarmonicLogSpatialReceiver (j x)=c30rTod5HarmonicLogSpatialReceiver (sec x):=by
    change Real.log (x 0) • endUnitAxis 0+x 1 • endUnitAxis 1+x 2 • endUnitAxis 2=_
    rfl
  have t₀:axisRead 0 (j x)=h x:=rfl
  have y₀:actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver (j x))=y x:=by
    rw [sameAngles]
  have read: N.product.symm (X (j x))=(N.a⁻¹*(ε*axisRead 0 (j x)),k.symm
      (actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver (j x)))):=(Wread (j x) WJ).2.1
  refine ⟨yy XU,?_⟩
  apply N.product.symm.injective
  rw [read,N.product.symm_apply_apply,t₀,y₀]
  have H:N.a⁻¹*(ε*h x)=u (k.symm (y x)):=by
    dsimp only [h]
    field_simp [N.a0.ne',ep.ne']
  rw [H]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_harmonic_log_graph_is_the_same_original_stationary_section_at_every_point_of_the_true_comparison_buffer
