import C30RSeatHorizontalGlobalTensor
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
theorem c30rEveryTangentReadsRaisedNormal (G:Cov2) (p:GraphSlopeField) (x:SpaceTimeModel)
    (gs:(G x).transpose=G x) (hp:0<stationaryGraphPressure G p x) :
    let ν:=stationaryGraphNormalCoord G p x
    let α:=actualFillingTimeGraphConormal (p x)
    chartB G x ν ν= -1 ∧
    (∀ u:SpaceTimeModel,chartB G x ν u= -(Real.sqrt (stationaryGraphPressure G p x))⁻¹*(α ⬝ᵥ (fun i=>u i))) := by
  intro ν α
  let P:=stationaryGraphPressure G p x
  let β:V4:=(G x)⁻¹ *ᵥ α
  let n:V4:=fun i=>ν i
  let d:=Real.sqrt P
  have du:0<d:=Real.sqrt_pos.mpr hp
  have ds:d^2=P:=Real.sq_sqrt hp.le
  have gu:=c30rPressure_forces_metric_nonsingular G p x hp
  have ex:n=(-d⁻¹) • β:=by
    funext i
    have r:=actualFilling_true_normal_same_full_conormal_raised G p x i
    change n i= -(β i)/d at r
    rw [r]
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have low:G x *ᵥ n=(-d⁻¹) • α:=by
    rw [ex,Matrix.mulVec_smul,show β=(G x)⁻¹ *ᵥ α from rfl,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ gu,Matrix.one_mulVec]
  have pair (u:SpaceTimeModel):chartB G x ν u= -d⁻¹*(α ⬝ᵥ (fun i=>u i)):=by
    have sy (i j:Ix4):G x i j=G x j i:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m j i) gs
    have m:chartB G x ν u=(G x *ᵥ n) ⬝ᵥ (fun j=>u j):=by
      rw [chartB_eval]
      change (∑ i,∑ j,G x i j*(n i*u j))=∑ j,(∑ i,G x j i*n i)*u j
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [sy i j];ring
    rw [m,low]
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have invs:((G x)⁻¹).transpose=(G x)⁻¹:=by rw [Matrix.transpose_nonsing_inv,gs]
  have quad:P= -(α ⬝ᵥ β):=actualFilling_true_pressure_same_full_conormal_quadratic G p x invs
  have val:α ⬝ᵥ n= -d⁻¹*(α ⬝ᵥ β):=by
    rw [ex]
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i hi;ring
  constructor
  · rw [pair]
    change -d⁻¹*(α ⬝ᵥ n)= -1
    rw [val,show α ⬝ᵥ β= -P from by linarith only [quad],←ds]
    field_simp [du.ne']
    <;>ring
  · exact pair
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

theorem c30rNativeTensorFromActualChartRows (B:MetricField M) (G:Cov2) (r:SpaceTimeModel→M) (x:SpaceTimeModel)
    (eq:∀ i j,G x i j=B (r x) (mfderiv STModel STModel r x (eAxis i)) (mfderiv STModel STModel r x (eAxis j))) (u v:SpaceTimeModel) :
    chartB G x u v=B (r x) (mfderiv STModel STModel r x u) (mfderiv STModel STModel r x v) := by
  let J:SpaceTimeModel→L[ℝ]TVec (r x):=mfderiv STModel STModel r x
  have row (i j:Ix4):chartB G x (eAxis i) (eAxis j)=B (r x) (J (eAxis i)) (J (eAxis j)):=by
    apply Eq.trans (b:=G x i j) _ (eq i j)
    rw [chartB_eval]
    have ea (k a:Ix4):eAxis k a=if a=k then (1:ℝ) else 0:=rfl
    simp [ea,mul_ite]
  change chartB G x u v=B (r x) (J u) (J v)
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,row]

theorem c30rTrueSharpChartAllTangentRead
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (u v:SpaceTimeModel) :
    chartB (c30rGSharpFromOriginal D Q p s) z u v=c30rGlobalSharpTensor Q s (c30rSourceRoom D p z)
      (mfderiv STModel STModel (c30rSourceRoom D p) z u) (mfderiv STModel STModel (c30rSourceRoom D p) z v) :=
  c30rNativeTensorFromActualChartRows _ _ _ _ (c30rEveryChartReadsSameSharpGlobalTensor D Q p s z hz) u v

#print axioms c30rEveryTangentReadsRaisedNormal
#print axioms c30rTrueSharpChartAllTangentRead
end
end EMClassification.Tod4
