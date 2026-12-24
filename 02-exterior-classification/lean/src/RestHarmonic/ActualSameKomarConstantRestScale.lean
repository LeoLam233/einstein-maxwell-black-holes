import integration_tod3.RestActualSpatialClosedTwoVector

/-! A single positive rest-time normalization scales the
physical corrected Komar form, not its orientation. The genuine
closed atlas book and its far zero-flux conclusion are unchanged
except for this constant scalar. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000

def RestActualSpatialClosedOrientedTwo.scale
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (B : RestActualSpatialClosedOrientedTwo A) (c : ℝ) : RestActualSpatialClosedOrientedTwo A := by
  refine {
    form := fun p z=>c • B.form p z
    smoothForm := ?_
    skew := ?_
    sign := B.sign
    signLocal := B.signLocal
    signChange := B.signChange
    physicalPull := ?_
    closed := ?_ }
  · intro p i j
    change ContDiffOn ℝ ∞ (fun z=>c*B.form p z i j) _
    exact contDiffOn_const.mul (B.smoothForm p i j)
  · intro p z hz i j
    change c*B.form p z i j= -(c*B.form p z j i)
    rw [B.skew p z hz i j,mul_neg]
  · intro p q x hx
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    change c • B.form p (A.chart p x)=J.transpose*(c • B.form q (A.chart q x))*J
    rw [B.physicalPull p q x hx,Matrix.mul_smul,Matrix.smul_mul]
  · intro p y hy
    have D (i : Ix3) :
        normCutSpatialPartial (fun z=>restActualSpatialCyclicDensity (c • B.form p z) i) y i=
          c*normCutSpatialPartial (fun z=>restActualSpatialCyclicDensity (B.form p z) i) y i := by
      let F := fun z=>restActualSpatialCyclicDensity (B.form p z) i
      have h : DifferentiableAt ℝ F y :=
        (((B.smoothForm p (actualSpatialNext i) (actualSpatialPrev i)) y hy).contDiffAt
          ((A.chart p).open_target.mem_nhds hy)).differentiableAt (by simp)
      unfold normCutSpatialPartial
      change fderiv ℝ (fun z=>c*F z) y (endUnitAxis i)=c*fderiv ℝ F y (endUnitAxis i)
      rw [(h.hasFDerivAt.const_mul c).fderiv,_root_.smul_apply,smul_eq_mul]
    simp_rw [D,←Finset.mul_sum,B.closed p y hy,mul_zero]

theorem RestActualSpatialClosedOrientedTwo.scale_has_same_orientation
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (B : RestActualSpatialClosedOrientedTwo A) (c : ℝ) :
    (B.scale c).sign=B.sign := rfl

#print axioms RestActualSpatialClosedOrientedTwo.scale
#print axioms RestActualSpatialClosedOrientedTwo.scale_has_same_orientation
end
end EMClassification.Tod3.RestHarmonic
