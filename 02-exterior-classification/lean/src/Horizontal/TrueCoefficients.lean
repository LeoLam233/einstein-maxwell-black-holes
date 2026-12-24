import C30RSeatHorizontalFirstJets
import integration_tod3.RestActualNativeSpacetimeTensorPull
import Mathlib.Analysis.Matrix.Normed

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

abbrev C30ROldData := (Matrix Ix4 Ix4 ℝ)×ℝ×ℝ×ℝ
def c30rOldData (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) (p : C30RBase H)
    (z : SpaceTimeModel) : C30ROldData := (c30rSourceMetric D p z,Q.a (c30rSourceRoom D p z),Q.b (c30rSourceRoom D p z),Q.ψ (c30rSourceRoom D p z))

theorem c30rInsideSourceOpen (H : ClassificationInput (M:=M) (S:=S)) (p : C30RBase H) :
    IsOpen {z | c30rInsideSource H p z} := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  exact (isOpen_extChartAt_target p).preimage (continuous_snd.comp actualAxisRepack.continuous)

theorem c30rOldDataDifferentiable (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (hz : c30rInsideSource H p z) : DifferentiableAt ℝ (c30rOldData D Q p) z := by
  let U := {w | c30rInsideSource H p w}
  let r := c30rSourceRoom D p
  have o := c30rInsideSourceOpen H p
  have sm : ContMDiffOn STModel STModel ∞ r U := fun w hw=>(c30rSourceRoomSmooth D p w hw).contMDiffWithinAt
  have g (i j : Ix4) : DifferentiableAt ℝ (fun w=>c30rSourceMetric D p w i j) z :=
    ((rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor r H.g H.g_smooth U o sm i j).contDiffAt (o.mem_nhds hz)).differentiableAt (by simp)
  have mat : DifferentiableAt ℝ (c30rSourceMetric D p) z := differentiableAt_pi.mpr (fun i=>differentiableAt_pi.mpr (g i))
  have rm := (c30rSourceRoomSmooth D p z hz).mdifferentiableAt (by simp)
  have yy : r z∈H.outside := (D.product (_, _)).property
  have a := ((Q.aDeriv _ yy).mdifferentiableAt.comp z rm).differentiableAt
  have b := ((Q.bDeriv _ yy).mdifferentiableAt.comp z rm).differentiableAt
  have c := ((Q.twistDeriv _ yy).mdifferentiableAt.comp z rm).differentiableAt
  exact mat.prodMk (a.prodMk (b.prodMk c))

def c30rDataRealD (t : ℝ×C30ROldData) : ℝ :=
  let v := t.2
  (t.1+(1-t.1)*((1+v.1 0 0+v.2.1^2+v.2.2.1^2)/2))^2+((1-t.1)*v.2.2.2/2)^2

def c30rDataDen (t : ℝ×C30ROldData) : ℝ := 1+c30rSourceLambda t.1*t.2.1 0 0
def c30rDataL (t : ℝ×C30ROldData) : ℝ := c30rDataRealD t/c30rDataDen t

def c30rDataG (t : ℝ×C30ROldData) (i j:Ix4) : ℝ :=
  let g:=t.2.1
  let l:=c30rSourceLambda t.1
  (c30rDataL t^(-(2/3):ℝ)*c30rDataRealD t)*
    (g i j-(l*(2+l*g 0 0)/(c30rDataDen t)^2)*(g i 0*g j 0))

theorem c30rDataRealDEqualsOriginal (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (z : SpaceTimeModel) (hz : c30rInsideSource H p z) :
    c30rDataRealD (s,c30rOldData D Q p z)=actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z) := by
  let g := c30rSourceMetric D p z
  let r := c30rSourceRoom D p z
  have gc := c30rSourceClockIsOriginal D p z hz
  have gg : g 0 0=H.g r (H.T r) (H.T r) := by
    change H.g r (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0)) (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))=_
    rw [gc]
  change (s+(1-s)*((1+g 0 0+Q.a r^2+Q.b r^2)/2))^2+((1-s)*Q.ψ r/2)^2=_
  rw [gg]
  simp only [actualPhysicalD,Function.comp_apply,Complex.normSq_apply,actualPhysicalChi,denominator,actualPhysicalErnst,
    Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.div_ofNat_re,Complex.one_re,
    Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.div_ofNat_im,Complex.one_im]
  dsimp only [r]
  ring

theorem c30rDataSourceMetricEquation (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (z : SpaceTimeModel) (hz : c30rInsideSource H p z) (i j : Ix4) :
    c30rDataG (s,c30rOldData D Q p z) i j=c30rGSharpFromOriginal D Q p s z i j := by
  let d:=c30rOldData D Q p z
  let g:=c30rSourceMetric D p z
  have gc := c30rSourceClockIsOriginal D p z hz
  have gg : g 0 0=H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z)) := by
    change H.g _ (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0)) (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))=_
    rw [gc]
  have den : c30rDataDen (s,d)=1-c30rSourceLambda s*(-H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z))) := by
    change 1+_*g 0 0=_
    rw [gg];ring
  have sw : c30rDataL (s,d)=c30rSourceL D Q p s z := by
    unfold c30rDataL c30rSourceL
    rw [den,c30rDataRealDEqualsOriginal D Q p s z hz]
  have T (a:Ix4) : (g *ᵥ stationTime) a=g a 0 := by
    simp [Matrix.mulVec,dotProduct,stationTime,mul_ite]
  have f : sharpNorm g stationTime= -(g 0 0) := by simpa only [gg] using c30rSourceMetricClock D p z hz
  change (c30rDataL (s,d)^(-(2/3):ℝ)*c30rDataRealD (s,d))*(g i j-((c30rSourceLambda s*(2+c30rSourceLambda s*g 0 0))/(c30rDataDen (s,d))^2)*(g i 0*g j 0))=_
  rw [sw,c30rDataRealDEqualsOriginal D Q p s z hz]
  have rt : rankTerm (g *ᵥ stationTime) (g *ᵥ stationTime) i j=(g *ᵥ stationTime) i*(g *ᵥ stationTime) j := by
    simp [rankTerm,Matrix.mul_apply]
  change _=(_)*(g i j-(sharpC (c30rSourceLambda s) (sharpNorm g stationTime)/(sharpQ (c30rSourceLambda s) (sharpNorm g stationTime))^2)*(rankTerm (g *ᵥ stationTime) (g *ᵥ stationTime) i j))
  rw [f,rt,T,T]
  simp only [sharpC,sharpQ,mul_neg,sub_neg_eq_add]
  rfl

#print axioms c30rOldDataDifferentiable
#print axioms c30rDataSourceMetricEquation
end
end EMClassification.Tod4
