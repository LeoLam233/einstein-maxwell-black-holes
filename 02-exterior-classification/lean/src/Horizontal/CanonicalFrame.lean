import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalCanonicalDivergence
import C30RSeatHorizontalMeasuredCurvature
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- The section-clock representative fixes the own, unlifted tangents.
Its zero slot is compatible with the true old g(T,T), not imposed as
an unrelated gauge for a different section. -/
theorem c30rCanonicalGaugeFixesEveryHeightColumn
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z)
    (hf:c30rOriginalF H (c30rSourceRoom D p z)<1) (i:Ix3):
    c30rNativeHorizontalGraphColumn D Q p s (c30rCanonicalHeightGauge D Q p s w) w z i=c30rGraphTangentColumn (c30rHeightSlope w z) i := by
  let U:=c30rGraphTangentColumn (c30rHeightSlope w z) i
  let v:=c30rCanonicalHeightGauge D Q p s w z
  let k:=c30rHeightSlope w z i
  let T:=eAxis 0
  let g:=c30rSourceMetric D p
  let y:=c30rSourceRoom D p z
  let f:=c30rOriginalF H y
  let d:=c30rOriginalActiveD D Q p s z
  let L:=c30rSourceL D Q p s z
  let l:=c30rSourceLambda s
  let q:=sharpQ l f
  have sec:U=eAxis i.succ+k • T:=rfl
  have a:=c30rLambda_price s hs
  have q0:q≠0:=((sharp_parameters_positive l f a.1 a.2 hf).1).ne'
  have lq:L*(1-l*f)=d:=by change d/q*q=d;rw [div_mul_cancel₀ _ q0]
  have tv:chartB g z T T= -f:=by
    rw [chartB_axes]
    have e:sharpNorm (g z) stationTime=f:=c30rSourceMetricClock D p z hz
    simpa [sharpNorm,stationTime,Matrix.mulVec,dotProduct,mul_ite,ite_mul] using congrArg Neg.neg e
  have vv:c30rGaugeOne v U= -l*L*g z 0 i.succ-(1-L)*k+k*(1-d):=by
    rw [sec,map_add,map_smul,smul_eq_mul,c30rGaugeOne_axis,c30rGaugeOne_axis];rfl
  have gu:chartB g z T U=g z 0 i.succ+k*(-f):=by rw [sec,map_add,map_smul,smul_eq_mul,chartB_axes,tv]
  have fee: (-l*L)*chartB g z T U-c30rGaugeOne v U=0:=by rw [vv,gu];linear_combination -(k*lq)
  change U+((-l*L)*chartB g z T U-c30rGaugeOne v U) • T=U;rw [fee,zero_smul,add_zero]

/-- In the canonical section-clock representative, the SAME immersion
has the genuine unit normal, ordinary tangent Gram, physical N, and
the same maximal Levi-Civita trace; these are not free chart inputs. -/
theorem c30rTrueCanonicalHeightHasItsOwnOrdinaryShape (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let v:=c30rCanonicalHeightGauge D Q p s w
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let J:=fun i=>fderiv ℝ (c30rHeightPoint w) b (endUnitAxis i)
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let K:=c30rLeviCivitaShape A n z J
    (∀ᶠ y in 𝓝 z,chartB A y (n y) (n y)= -1) ∧ (∀i,chartB A z (n z) (J i)=0) ∧ (∀i j,chartB A z (J i) (J j)=h i j) ∧
      chartVectorDivergence A n z=(h⁻¹*K).trace ∧
       (c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b ↔ (h⁻¹*K).trace=0) := by
  intro z v A n J h K
  have spa:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=spa.symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨norm,vd,vt⟩:=c30rCanonicalHeightGaugeJets D Q p s hs w z hz hf dd
  let E:=c30rNativeHorizontalGraphColumn D Q p s v w z
  have col:E=J:=funext (fun i=>(c30rCanonicalGaugeFixesEveryHeightColumn D Q p s hs w z hz hf i).trans (c30rTrueTangentColumnOfHeight w b (wd.differentiableAt (by norm_num)) i).symm)
  obtain ⟨_,_,_,_,un⟩:=c30rActualRankFieldAndNormalJets D Q p s hs w z hz hf dd hp v (Eventually.of_forall norm) vd
  obtain ⟨perp,pair,_⟩:=c30rMeasuredRankTrueHorizontalFrame D Q p s hs v w b (wd.differentiableAt (by norm_num)) hz hf (norm z) hp
  have tr:=c30rActualSharpDivergenceIsTrueHorizontalCurvature D Q p s hs w b wd hz hf hp v (Eventually.of_forall norm) vd (Eventually.of_forall vt)
  change _ ∧ (∀i,chartB A z (n z) (J i)=0) ∧ (∀i j,chartB A z (J i) (J j)=h i j) ∧ _ ∧ _
  dsimp only [K];rw [←col];exact ⟨un,perp,pair,tr⟩

#print axioms c30rTrueCanonicalHeightHasItsOwnOrdinaryShape
end
end EMClassification.Tod4

