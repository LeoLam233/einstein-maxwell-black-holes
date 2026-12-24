import C30RSeatHorizontalPhysicalFloors

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rInsideSource (H : ClassificationInput (M:=M) (S:=S)) (p : OrbitSpace H.flow H.outside) (z : SpaceTimeModel) : Prop :=
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  (actualAxisRepack z).2∈(extChartAt CutModel p).target

theorem c30rSourceClockIsOriginal (D : RestActualOriginalPhysicalEndReceipt H τ) (p : OrbitSpace H.flow H.outside)
    (z : SpaceTimeModel) (hz : c30rInsideSource H p z) :
    mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0)=H.T (c30rSourceRoom D p z) := by
  let r := c30rSourceRoom D p
  let a := fun t : ℝ=>z+t • eAxis 0
  have a0 : a 0=z := by simp [a]
  have da : HasDerivAt a (eAxis 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add z
  have mda : mfderiv RModel STModel a 0 (1:ℝ)=eAxis 0 := by rw [da.hasFDerivAt.hasMFDerivAt.mfderiv]; change (1:ℝ) • eAxis 0=eAxis 0; rw [one_smul]
  have dr := (c30rSourceRoomSmooth D p z hz).mdifferentiableAt (by simp)
  have dr' : MDifferentiableAt STModel STModel r (a 0) := a0.symm ▸ dr
  have link := mfderiv_comp_apply (I:=RModel) (I':=STModel) (I'':=STModel) 0 dr' da.differentiableAt.mdifferentiableAt (1:ℝ)
  rw [mda,a0] at link
  have germ : r∘a=(fun t=>H.flow.eval t (r z)) := funext (fun t=>c30rSourceRoomFlow D p z t)
  have orig : mfderiv RModel STModel (fun t=>H.flow.eval t (r z)) 0 (1:ℝ)=H.T (r z) := by
    have d := (H.complete_generator (r z)).2 0
    change mfderiv RModel STModel (fun t=>H.flow.eval t (r z)) 0 (1:ℝ)=H.T (H.flow.eval 0 (r z)) at d
    rwa [H.flow.zero] at d
  exact link.symm.trans (germ ▸ orig)

theorem c30rSourceMetricClock (D : RestActualOriginalPhysicalEndReceipt H τ) (p : OrbitSpace H.flow H.outside)
    (z : SpaceTimeModel) (hz : c30rInsideSource H p z) :
    sharpNorm (c30rSourceMetric D p z) stationTime= -H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z)) := by
  have c := c30rSourceClockIsOriginal D p z hz
  change -(stationTime ⬝ᵥ ((c30rSourceMetric D p z) *ᵥ stationTime))=_
  simp only [dotProduct,Matrix.mulVec,stationTime,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,c30rSourceMetric,Matrix.of_apply,c]

theorem c30rSourceMetricFlow (D : RestActualOriginalPhysicalEndReceipt H τ) (p : OrbitSpace H.flow H.outside)
    (z : SpaceTimeModel) (hz : c30rInsideSource H p z) (t : ℝ) :
    c30rSourceMetric D p (z+t • eAxis 0)=c30rSourceMetric D p z := by
  let r := c30rSourceRoom D p
  let g := H.flow.eval t
  let f := fun y : SpaceTimeModel=>y+t • eAxis 0
  have tr : c30rInsideSource H p (f z) := by
    unfold c30rInsideSource f; rw [actual_axisRepack_translate]; exact hz
  have sm₀ := (c30rSourceRoomSmooth D p z hz).mdifferentiableAt (by simp)
  have sm₁ := (c30rSourceRoomSmooth D p (f z) tr).mdifferentiableAt (by simp)
  have gf := (H.metric_stationary t).1.contMDiffAt (x:=r z)
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ SpaceTimeModel) z := (hasFDerivAt_id z).add_const _
  have dfg (v : SpaceTimeModel) : mfderiv STModel STModel f z v=v := by rw [df.hasMFDerivAt.mfderiv]; rfl
  have eq : r∘f=g∘r := funext (fun x=>c30rSourceRoomFlow D p x t)
  have at' := congrFun eq z
  change r (f z)=g (r z) at at'
  have diff (v : SpaceTimeModel) : mfderiv STModel STModel r (f z) v=
      mfderiv STModel STModel g (r z) (mfderiv STModel STModel r z v) := by
    have x := mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel) z sm₁ df.differentiableAt.mdifferentiableAt v
    rw [dfg,eq] at x
    exact x.symm.trans (mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel) z (gf.mdifferentiableAt (by simp)) sm₀ v)
  ext i j
  change H.g (r (f z)) (mfderiv STModel STModel r (f z) (eAxis i)) (mfderiv STModel STModel r (f z) (eAxis j))=_
  rw [diff,diff,at']
  exact ((H.metric_stationary t).2 _ _ _).symm

theorem c30rTrueSourceScalarFlow (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : OrbitSpace H.flow H.outside) (z : SpaceTimeModel) (hz : c30rInsideSource H p z) (t s : ℝ) :
    c30rSourceL D Q p s (z+t • eAxis 0)=c30rSourceL D Q p s z ∧
    c30rGSharpFromOriginal D Q p s (z+t • eAxis 0)=c30rGSharpFromOriginal D Q p s z := by
  let r := c30rSourceRoom D p
  have inside : r z∈H.outside := (D.product (_, _)).property
  have tr : c30rInsideSource H p (z+t • eAxis 0) := by
    unfold c30rInsideSource; rw [actual_axisRepack_translate]; exact hz
  have ch (w : SpaceTimeModel) (ww : c30rInsideSource H p w) : -H.g (r w) (H.T (r w)) (H.T (r w))=sharpNorm (c30rSourceMetric D p w) stationTime := (c30rSourceMetricClock D p w ww).symm
  have g := c30rSourceMetricFlow D p z hz t
  have a := Q.aFlow (r z) inside t
  have b := Q.bFlow (r z) inside t
  have ψ := Q.twistFlow (r z) inside t
  have mov : r (z+t • eAxis 0)=H.flow.eval t (r z) := c30rSourceRoomFlow D p z t
  rw [←mov] at a b ψ
  have e : actualPhysicalErnst H Q.a Q.b Q.ψ (r (z+t • eAxis 0))=actualPhysicalErnst H Q.a Q.b Q.ψ (r z) := by
    simp only [actualPhysicalErnst,ch _ tr,ch _ hz,g,a,b,ψ]
  have d : actualPhysicalD H Q.a Q.b Q.ψ s (r (z+t • eAxis 0))=actualPhysicalD H Q.a Q.b Q.ψ s (r z) := by
    simp only [actualPhysicalD,Function.comp_apply,actualPhysicalChi,e]
  have h : c30rSourceL D Q p s (z+t • eAxis 0)=c30rSourceL D Q p s z := by
    change _/(1-c30rSourceLambda s*(-H.g (r (z+t • eAxis 0)) (H.T (r (z+t • eAxis 0))) (H.T (r (z+t • eAxis 0)))))= _/(1-c30rSourceLambda s*(-H.g (r z) (H.T (r z)) (H.T (r z))))
    rw [d,ch _ tr,ch _ hz,g]
  refine ⟨h,?_⟩
  unfold c30rGSharpFromOriginal
  rw [h,g,d]

#print axioms c30rTrueSourceScalarFlow
end
end EMClassification.Tod4
