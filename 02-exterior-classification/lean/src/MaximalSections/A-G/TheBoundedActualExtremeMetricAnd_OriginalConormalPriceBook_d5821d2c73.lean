import C30RTod5TheUniversalPhysicalSlopeCurrentIsSmoothInTheTrueMatrixAndConormalAndHasUniformDerivativesOnEachCompactRegularPriceBookR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "S" => Tod5PhysicalMatrixAndGraphSlope

def c30rTod5SameInverseMatrixSlopeSquare (A:M4)(p:V):ℝ:=
  0-A 0 0+2*(∑i:Ix3,A 0 i.succ*p i)-
    ∑i:Ix3,∑j:Ix3,A i.succ j.succ*p i*p j

/-- Keep the physical inverse as an extra written matrix on the closed
bounded price book. The literal matrix product keeps the inverse equal
on the compact closure, and the same original pressure is a polynomial
of this inverse and the slope. No continuity in the scale is presumed. -/
theorem c30rTod5_one_actual_determinant_inverse_and_conormal_price_puts_every_true_written_metric_and_slope_in_one_compact_regular_chamber
    (B d q:ℝ)(dp:0<d)(qp:0<q):
    ∃K:Set S,IsCompact K ∧ K⊆c30rTod5PhysicalSlopeCurrentRoom ∧
    ∃P>0,
      (∀s∈K,c30rTod5OwnMatrixConormalPressure s≤P) ∧
      ∀(A:M4)(p:V),‖A‖≤B→‖A⁻¹‖≤B→‖p‖≤B→A.det≤ -d→
        q≤c30rTod5OwnMatrixConormalPressure (A,p)→(A,p)∈K:=by
  let T:=(M4×M4)×V
  let L:T→M4:=fun y=>y.1.1
  let R:T→M4:=fun y=>y.1.2
  let Q:T→V:=Prod.snd
  let Ω:Set T:=closedBall 0 B∩{y: T|(L y).det≤ -d}∩{y|L y*R y=1}∩
      {y|q≤c30rTod5SameInverseMatrixSlopeSquare (R y) (Q y)}
  let E(i j:Ix4):M4→L[ℝ]ℝ:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i)
  have l(i j:Ix4):ContDiff ℝ ∞ (fun y:T=>L y i j):=(E i j).contDiff.comp (contDiff_fst.comp contDiff_fst)
  have rc(i j:Ix4):Continuous (fun y:T=>R y i j):=(E i j).continuous.comp (continuous_snd.comp continuous_fst)
  have pc(i:Ix3):Continuous (fun y:T=>Q y i):=
    (show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).continuous.comp continuous_snd
  have s:Continuous (fun y:T=>c30rTod5SameInverseMatrixSlopeSquare (R y) (Q y)):=by
    exact ((continuous_const.sub (rc 0 0)).add (continuous_const.mul
      (continuous_finset_sum _ (fun i _=>(rc 0 i.succ).mul (pc i))))).sub
      (continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>
        ((rc i.succ j.succ).mul (pc i)).mul (pc j))))
  have lc:Continuous (fun y:T=>(L y).det):=continuousOn_univ.mp
    (actualMatrix_det_contDiffOn univ L (fun i j=>(l i j).contDiffOn)).continuousOn
  have mult:Continuous (fun y:T=>L y*R y):=(continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)
  have Oc:IsCompact Ω:=(((isCompact_closedBall (0:T) B).inter_right
    (isClosed_le lc continuous_const)).inter_right (isClosed_eq mult continuous_const)).inter_right
    (isClosed_le continuous_const s)
  let f:T→S:=fun y=>(L y,Q y)
  let K:=f '' Ω
  have Ki:IsCompact K:=Oc.image ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have Rin(y:T)(hy:y∈Ω):R y=(L y)⁻¹:=by
    have u:IsUnit (L y).det:=isUnit_iff_ne_zero.mpr (lt_of_le_of_lt hy.1.1.2 (neg_lt_zero.mpr dp)).ne
    have t:L y*R y=1:=hy.1.2
    calc
      R y=(L y)⁻¹*(L y*R y):=(Matrix.nonsing_inv_mul_cancel_left (L y) (R y) u).symm
      _=(L y)⁻¹:=by rw [t,mul_one]
  have p(y:T)(hy:y∈Ω):c30rTod5OwnMatrixConormalPressure (f y)=c30rTod5SameInverseMatrixSlopeSquare (R y) (Q y):=by
    rw [Rin y hy]
    rfl
  have Ks:K⊆c30rTod5PhysicalSlopeCurrentRoom:=by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨lt_of_le_of_lt ha.1.1.2 (neg_lt_zero.mpr dp),qp.trans_le ((p a ha).symm ▸ ha.2)⟩
  obtain ⟨a,ha⟩:=Oc.bddAbove_image s.continuousOn
  let U:=max 1 a
  refine ⟨K,Ki,Ks,U,(by norm_num:0<(1:ℝ)).trans_le (le_max_left _ _),?_ ,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (p y hy).trans_le ((ha (mem_image_of_mem _ hy)).trans (le_max_right _ _))
  · intro A v a₀ a₁ v₀ D Pr
    let y:T:=((A,A⁻¹),v)
    have h:y∈closedBall 0 B:=by
      rw [mem_closedBall,dist_zero_right]
      exact max_le (max_le a₀ a₁) v₀
    have unit:IsUnit A.det:=isUnit_iff_ne_zero.mpr (lt_of_le_of_lt D (neg_lt_zero.mpr dp)).ne
    exact ⟨y,⟨⟨⟨h,D⟩,Matrix.mul_nonsing_inv A unit⟩,Pr⟩,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_determinant_inverse_and_conormal_price_puts_every_true_written_metric_and_slope_in_one_compact_regular_chamber
