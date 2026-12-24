import C30RSeatHorizontalSpacelike
import TOD4_GRAPH_ACTUAL_FILLING_TRUE_SHEAR_SYMBOL_SLOTS_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

theorem c30rTrueSharpChartNegativeDet
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H) (s:ℝ)
    (hs:s∈Icc (0:ℝ) 1) (f:GraphSlopeField) (z:SpaceTimeModel) (hz:c30rInsideSource H p z)
    (hf:c30rOriginalF H (c30rSourceRoom D p z)<1) (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) f z) :
    (c30rGSharpFromOriginal D Q p s z).det<0 := by
  let G:=c30rGSharpFromOriginal D Q p s
  let y:=c30rSourceRoom D p z
  let J:=mfderiv STModel STModel (c30rSourceRoom D p) z
  obtain ⟨A,frame⟩:=c30rGlobalSharpNativeLorentzFrame Q s hs y hf
  let K:R4:=fun a i=>A (J (eAxis i)) a
  have mat:G z=K.transpose*ηLorentzFour*K:=by
    ext i j
    rw [show G z i j=c30rGlobalSharpTensor Q s y (J (eAxis i)) (J (eAxis j)) from c30rEveryChartReadsSameSharpGlobalTensor D Q p s z hz i j,frame]
    rw [actual_lorentz_normal_matrix,Matrix.mul_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Matrix.mul_diagonal,lorentzSign,K]
    rfl
  have gu:=(c30rPressure_forces_metric_nonsingular G f z hp).ne_zero
  have eq:(G z).det= -(K.det^2):=by rw [mat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det];ring
  exact lt_of_le_of_ne (eq.trans_le (neg_nonpos.mpr (sq_nonneg _))) gu

def c30rInducedSharpGram (G:Cov2) (v:GraphSlopeField) (z:SpaceTimeModel):Matrix Ix3 Ix3 ℝ :=
  actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) (v z))

theorem c30rOwnInducedVolumeFromGraphPressure (G:Cov2) (p:GraphSlopeField) (z:SpaceTimeModel)
    (sy:(G z).transpose=G z) (dg:(G z).det<0) (hp:0<stationaryGraphPressure G p z) :
    Real.sqrt (c30rInducedSharpGram G p z).det=Real.sqrt (stationaryGraphPressure G p z)*chartVolumeDensity G z := by
  let g:=G z
  let P:=stationaryGraphPressure G p z
  let A:=actualFillingGraphShearedMetric g (p z)
  have du:IsUnit g.det:=isUnit_iff_ne_zero.mpr dg.ne
  have d:A.det=g.det:=(actualFilling_graph_shear_pressure_no_rescale g (p z) du).1
  have unit:IsUnit A.det:=d ▸ du
  have inv:(g⁻¹).transpose=g⁻¹:=by rw [Matrix.transpose_nonsing_inv,sy]
  have c:=(actualFilling_actual_graph_shear_inverse_physical_slots g (p z) du inv).1
  have e:A⁻¹ 0 0= -P:=by
    rw [c]
    unfold P stationaryGraphPressure
    change g⁻¹ 0 0-2*(∑ j:Ix3,g⁻¹ 0 j.succ*p z j)+(∑ i:Ix3,∑ j:Ix3,g⁻¹ i.succ j.succ*p z i*p z j)=_
    ring
  have gram:(c30rInducedSharpGram G p z).det=P*(-g.det):=by
    change (actualFillingAdaptedSpatialMetric A).det=_
    rw [actualFilling_adapted_spatial_det_same_pressure A unit,d,e];ring
  rw [gram,Real.sqrt_mul hp.le]
  change _=Real.sqrt P*Real.sqrt |g.det|
  rw [abs_of_neg dg]

theorem c30rPhysicalInducedSharpVolume (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (f:GraphSlopeField) (z:SpaceTimeModel) (hz:c30rInsideSource H p z)
    (hf:c30rOriginalF H (c30rSourceRoom D p z)<1) (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) f z) :
    let G:=c30rGSharpFromOriginal D Q p s
    Real.sqrt (c30rInducedSharpGram G f z).det=Real.sqrt (stationaryGraphPressure G f z)*chartVolumeDensity G z :=
  c30rOwnInducedVolumeFromGraphPressure _ f z (c30rPhysicalSharp_symmetric D Q p s z) (c30rTrueSharpChartNegativeDet D Q p s hs f z hz hf hp) hp

#print axioms c30rTrueSharpChartNegativeDet
#print axioms c30rPhysicalInducedSharpVolume
end
end EMClassification.Tod4
