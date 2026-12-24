import C30RSeatHorizontalInducedVolume
import C30RSeatHorizontalNativeShift
import C30RSeatHorizontalRegisteredRank
import C30RSeatHorizontalLiftedNormal
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

theorem c30rSharpGramIsOnTheActualGraphColumns (G:Cov2) (p:GraphSlopeField) (z:SpaceTimeModel) (i j:Ix3) :
    c30rInducedSharpGram G p z i j=chartB G z (c30rGraphTangentColumn (p z) i) (c30rGraphTangentColumn (p z) j) := by
  let b:=actualFillingGraphSlopeCovector (p z)
  let A:=c30rCoordinateRankLift b 1
  have mat:fluxTransferMatrix A=actualRankA actualFillingGraphTimeDirection b 1:=by
    ext r k
    rw [fluxTransferMatrix_apply]
    change (eAxis k+((1:ℝ)⁻¹*c30rGaugeOne b (eAxis k)) • eAxis 0) r=_
    rw [c30rGaugeOne_axis,inv_one,one_mul]
    change (if r=k then 1 else 0)+b k*(if r=0 then 1 else 0)=_
    simp [actualRankA,Matrix.one_apply,rankTerm_slot,actualFillingGraphTimeDirection,mul_comm]
  have cc (k:Ix3):A (eAxis k.succ)=c30rGraphTangentColumn (p z) k:=by
    change eAxis k.succ+((1:ℝ)⁻¹*c30rGaugeOne b (eAxis k.succ)) • eAxis 0=_
    rw [c30rGaugeOne_axis,inv_one,one_mul];rfl
  have e:=fluxTransferMatrix_pair G z A i.succ j.succ
  rw [cc,cc,mat] at e
  change ((1:ℝ) • ((actualRankA actualFillingGraphTimeDirection b 1).transpose*(G z)*actualRankA actualFillingGraphTimeDirection b 1)) i.succ j.succ=_
  rw [one_smul];exact e

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

def c30rTrueInducedHorizontalGram (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel):Matrix Ix3 Ix3 ℝ :=
  let y:=c30rLocalGraphInSpacetime D p w b
  let S:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  Matrix.of (fun i j=>c30rGlobalBaseTensor Q s y (S (endUnitAxis i)) (S (endUnitAxis j)))

theorem c30rTrueNativeGraphColumn (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H)
    (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b) (hz:c30rInsideSource H p (c30rHeightPoint w b)) (i:Ix3) :
    let z:=c30rHeightPoint w b
    mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b (endUnitAxis i)=
      mfderiv STModel STModel (c30rSourceRoom D p) z (c30rGraphTangentColumn (c30rHeightSlope w z) i) := by
  intro z
  let J:=mfderiv STModel STModel (c30rSourceRoom D p) z
  have up:HasFDerivAt (c30rHeightPoint w) _ b:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b (wd.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have d:=mfderiv_comp_apply (I:=CutModel) (I':=STModel) (I'':=STModel) b ((c30rSourceRoomSmooth D p z hz).mdifferentiableAt (by simp)) up.differentiableAt.mdifferentiableAt (endUnitAxis i)
  exact d.trans (congrArg (fun v:SpaceTimeModel=>J v) ((DFunLike.congr_fun up.differentiableAt.hasFDerivAt.hasMFDerivAt.mfderiv (endUnitAxis i)).trans
    (c30rTrueTangentColumnOfHeight w b wd i)))

theorem c30rTrueTwoInducedGraphGrams
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H) (s:ℝ)
    (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b) (hz:c30rInsideSource H p (c30rHeightPoint w b)) :
    let z:=c30rHeightPoint w b
    let y:=c30rLocalGraphInSpacetime D p w b
    let G:=c30rGSharpFromOriginal D Q p s
    c30rInducedSharpGram G (c30rHeightSlope w) z=c30rGlobalL Q s y^(-(2/3):ℝ) • c30rTrueInducedHorizontalGram D Q p s w b := by
  intro z y G
  let J:=mfderiv STModel STModel (c30rSourceRoom D p) z
  let U:=fun i:Ix3=>c30rGraphTangentColumn (c30rHeightSlope w z) i
  let V:=fun i:Ix3=>mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b (endUnitAxis i)
  have col (i:Ix3):V i=J (U i):=c30rTrueNativeGraphColumn D p w b wd hz i
  ext i j
  rw [c30rSharpGramIsOnTheActualGraphColumns,c30rTrueSharpChartAllTangentRead D Q p s z hz]
  change c30rGlobalSharpTensor Q s y (J (U i)) (J (U j))=c30rGlobalL Q s y^(-(2/3):ℝ)*c30rGlobalBaseTensor Q s y (V i) (V j)
  rw [col,col,c30rGlobalSharpIsSameBaseConformal];rfl

theorem c30rTruePhysicalHorizontalVolumeOnActualGraph
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    let z:=c30rHeightPoint w b
    let G:=c30rGSharpFromOriginal D Q p s
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let L:=c30rGlobalL Q s (c30rLocalGraphInSpacetime D p w b)
    0<h.det ∧ L⁻¹*Real.sqrt h.det=Real.sqrt (stationaryGraphPressure G (c30rHeightSlope w) z)*chartVolumeDensity G z := by
  intro z G h L
  have lp:0<L:=c30rTrueGlobalLPositive Q s hs _ hf
  have neg:(G z).det<0:=c30rTrueSharpChartNegativeDet D Q p s hs _ z hz hf hp
  have vol:=c30rPhysicalInducedSharpVolume D Q p s hs (c30rHeightSlope w) z hz hf hp
  have eq:c30rInducedSharpGram G (c30rHeightSlope w) z=L^(-(2/3):ℝ) • h:=c30rTrueTwoInducedGraphGrams D Q p s w b wd hz
  have vp:0<chartVolumeDensity G z:=Real.sqrt_pos.mpr (abs_pos.mpr neg.ne)
  have hpos:0<(c30rInducedSharpGram G (c30rHeightSlope w) z).det:=Real.sqrt_pos.mp (vol.symm ▸ mul_pos (Real.sqrt_pos.mpr hp) vp)
  rw [eq,Matrix.det_smul] at hpos
  have pos:0<h.det:=pos_of_mul_pos_right hpos (pow_nonneg (Real.rpow_pos_of_pos lp _).le _)
  exact ⟨pos,(horizontalSharp_actual_volume_density h L lp pos.le).symm.trans ((congrArg (fun A:Matrix Ix3 Ix3 ℝ=>Real.sqrt A.det) eq).symm.trans vol)⟩

#print axioms c30rTruePhysicalHorizontalVolumeOnActualGraph
end
end EMClassification.Tod4
