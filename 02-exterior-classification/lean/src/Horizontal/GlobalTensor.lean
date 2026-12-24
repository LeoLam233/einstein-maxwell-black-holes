import C30RSeatHorizontalTrueCoefficients

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rOriginalF (H : ClassificationInput (M:=M) (S:=S)) (x:M) : ℝ := -(H.g x (H.T x) (H.T x))
def c30rGlobalL (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (x:M) : ℝ :=
  actualPhysicalD H Q.a Q.b Q.ψ s x / sharpQ (c30rSourceLambda s) (c30rOriginalF H x)

def c30rSharpFactor (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (x:M) : ℝ :=
  c30rGlobalL Q s x^(-(2/3):ℝ)*actualPhysicalD H Q.a Q.b Q.ψ s x

def c30rRankWeight (H : ClassificationInput (M:=M) (S:=S)) (s:ℝ) (x:M) : ℝ :=
  sharpC (c30rSourceLambda s) (c30rOriginalF H x)/(sharpQ (c30rSourceLambda s) (c30rOriginalF H x))^2

/-- The auxiliary horizontal graph metric g♯ (not the gauge-local
stationary transform g′) on the *original* four-dimensional tangent
bundle. The Einstein–Maxwell potentials and original Killing one-form
are shared by all radii, charts, heights, parameters and tangent slots. -/
def c30rGlobalSharpTensor (Q : ActualNormalizedErnstPotentials H) (s:ℝ) : MetricField M := fun x=>
  let ξ:=H.g x (H.T x)
  c30rSharpFactor Q s x • (H.g x-c30rRankWeight H s x • ξ.smulRight ξ)

theorem c30rGlobalSharpEval (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (x:M) (v w:TVec x) :
    c30rGlobalSharpTensor Q s x v w=c30rSharpFactor Q s x *
      (H.g x v w-c30rRankWeight H s x*(H.g x (H.T x) v*H.g x (H.T x) w)) := by
  rfl

theorem c30rGlobalSharpPrices (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (x:M) (f:c30rOriginalF H x<1) : 0<c30rSharpFactor Q s x ∧ 0≤c30rRankWeight H s x := by
  obtain ⟨l0,l1⟩:=c30rLambda_price s hs
  obtain ⟨q0,cc⟩:=sharp_parameters_positive _ _ l0 l1 f
  have ep:=c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q x f
  have D:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 x ep
  have dp : 0<actualPhysicalD H Q.a Q.b Q.ψ s x:=(sq_pos_of_pos D.1).trans_le D.2.2.1
  have lp : 0<c30rGlobalL Q s x:=div_pos dp q0
  exact ⟨mul_pos (Real.rpow_pos_of_pos lp _) dp,div_nonneg cc (sq_nonneg _)⟩

theorem c30rGlobalSharpPreservesOriginalTimelike (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (x:M) (hf:c30rOriginalF H x<1) (v:TVec x) (timelike:H.g x v v<0) : c30rGlobalSharpTensor Q s x v v<0 := by
  obtain ⟨ap,non⟩:=c30rGlobalSharpPrices Q s hs x hf
  rw [c30rGlobalSharpEval]
  exact mul_neg_of_pos_of_neg ap ((sub_le_self _ (mul_nonneg non (mul_self_nonneg _))).trans_lt timelike)

theorem c30rTrueSharpSpacelikeIsOriginal (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (x:M) (hf:c30rOriginalF H x<1) (v:TVec x) (sp:0<c30rGlobalSharpTensor Q s x v v) : 0<H.g x v v := by
  obtain ⟨ap,non⟩:=c30rGlobalSharpPrices Q s hs x hf
  rw [c30rGlobalSharpEval] at sp
  exact (pos_of_mul_pos_right sp ap.le).trans_le (sub_le_self _ (mul_nonneg non (mul_self_nonneg _)))

theorem c30rEveryChartReadsSameSharpGlobalTensor
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s:ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (i j:Ix4) :
    let y:=c30rSourceRoom D p z
    let v:=fun k=>mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis k)
    c30rGSharpFromOriginal D Q p s z i j=c30rGlobalSharpTensor Q s y (v i) (v j) := by
  intro y v
  let g:=c30rSourceMetric D p z
  let a:=c30rSharpFactor Q s y
  have old (i j:Ix4) : g i j=H.g y (v i) (v j) := rfl
  have time : v 0=H.T y:=c30rSourceClockIsOriginal D p z hz
  have ξ (i:Ix4) : (g *ᵥ stationTime) i=H.g y (H.T y) (v i) := by
    have eq : (g *ᵥ stationTime) i=g i 0 := by simp [Matrix.mulVec,dotProduct,stationTime,mul_ite]
    rw [eq,old,time,actualMetric_symmetry H.g H.lorentz y (v i) (H.T y)]
  have norm : sharpNorm g stationTime=c30rOriginalF H y:=c30rSourceMetricClock D p z hz
  rw [c30rGlobalSharpEval]
  change a*(g i j-(sharpC (c30rSourceLambda s) (sharpNorm g stationTime)/(sharpQ (c30rSourceLambda s) (sharpNorm g stationTime))^2)*rankTerm (g *ᵥ stationTime) (g *ᵥ stationTime) i j)=_
  have rt : rankTerm (g *ᵥ stationTime) (g *ᵥ stationTime) i j=(g *ᵥ stationTime) i*(g *ᵥ stationTime) j := by simp [rankTerm,Matrix.mul_apply]
  rw [norm,rt,ξ,ξ,old]
  rfl

#print axioms c30rEveryChartReadsSameSharpGlobalTensor
#print axioms c30rGlobalSharpPreservesOriginalTimelike
#print axioms c30rTrueSharpSpacelikeIsOriginal
end
end EMClassification.Tod4
