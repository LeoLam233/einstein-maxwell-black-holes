import C30RSeatHorizontalMeasuredCurvature
import C30RSeatHorizontalTrueOrthonormal
import C30RSeatHorizontalGraphGaugeJets
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



open Tod3.SpinClifford
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The canonical orthonormal shape has true matrix trace zero from
the sharp equation at a SINGLE point. No independent operator trace
or orthonormal frame is built into the hypotheses. -/
theorem c30rTheSamePointwiseSharpEquationExactlyGivesCanonicalTracefreeShape
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (good:W.c30rPrimitive Q s l) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs:ContDiffAt ℝ ∞ F (c30rHeightPoint w b)) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    let z:=c30rHeightPoint w b
    let v:=c30rReadOne F l
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let e:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let K:=c30rLeviCivitaShape A n z e
    let C:=actualSpinCoframe h
    let k:=C⁻¹.transpose*K*C⁻¹
    k.transpose=k ∧ (k.trace=0 ↔ c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b) := by
  intro z v A n e h K C k
  obtain ⟨_,_,gram,_⟩:=c30rPhysicalPositiveHorizontalGramMakesItsOwnFrame D Q p s hs w b (wd.differentiableAt (by norm_num)) hz hf hp
  change C.transpose*C=h at gram
  have hi:h⁻¹=C⁻¹*C⁻¹.transpose:=by rw [←gram,Matrix.mul_inv_rev,Matrix.transpose_nonsing_inv]
  have ks:K.transpose=K:=by
    ext i j
    change (2:ℝ)⁻¹*(chartB A z (e j) (chartCovariantVectorSlot A n z (e i))+chartB A z (e i) (chartCovariantVectorSlot A n z (e j)))=(2:ℝ)⁻¹*(chartB A z (e i) (chartCovariantVectorSlot A n z (e j))+chartB A z (e j) (chartCovariantVectorSlot A n z (e i)));ring
  have tr:k.trace=(h⁻¹*K).trace:=by
    change ((C⁻¹.transpose*K)*C⁻¹).trace=_;rw [Matrix.trace_mul_comm,hi,Matrix.mul_assoc]
  obtain ⟨norm,vd,vt⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have tz:=(c30rActualSharpDivergenceIsTrueHorizontalCurvature D Q p s hs w b wd hz hf hp v norm vd vt).2
  exact ⟨by dsimp only [k];simp only [Matrix.transpose_mul,Matrix.transpose_transpose,ks,Matrix.mul_assoc],by rw [tr];exact tz.symm⟩

#print axioms c30rTheSamePointwiseSharpEquationExactlyGivesCanonicalTracefreeShape
end
end EMClassification.Tod4
