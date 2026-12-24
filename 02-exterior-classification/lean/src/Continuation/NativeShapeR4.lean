import C30RLead14AngleShapeR2
import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER
import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_intrinsic_connection_has_its_actual_normal_chart_zero
    (H : SpatialCov2) (x a b : SpaceModel) (HD : ∀ v,graphMetricD H x v=0) :
    normCutIntrinsicGamma H x a b=0 := by
  have d (v : SpaceModel) : endMatrixDiff H x v=0 := HD v
  unfold normCutIntrinsicGamma normCutKoszulCov
  simp only [d, endMatrixPair,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,
    sub_self,add_zero,zero_div]
  change WithLp.toLp 2 ((H x)⁻¹.mulVec 0)=0
  rw [Matrix.mulVec_zero]; rfl

set_option maxHeartbeats 0 in
theorem c30rLead14_differentiation_of_the_real_intrinsic_connection
    (H : SpatialCov2) (U : Set SpaceModel) (Uo : IsOpen U) (x a b : SpaceModel) (X : x∈U)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>H y i l) U)
    (I : ∀ y∈U,IsUnit (H y).det) :
    DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma H y a b) x := by
  have d (v : SpaceModel) (i l : Ix3) : DifferentiableAt ℝ (fun y=>endMatrixDiff H y v i l) x := by
    change DifferentiableAt ℝ (fun y=>fderiv ℝ (fun q=>H q i l) y v) x
    exact ((((S i l).contDiffAt (Uo.mem_nhds X)).fderiv_right (m:=1) (by simp)).differentiableAt
      (by decide)).clm_apply (differentiableAt_const v)
  have m (v z w : SpaceModel) :
      DifferentiableAt ℝ (fun y=>endMatrixPair (endMatrixDiff H y v) z w) x := by
    unfold endMatrixPair
    exact DifferentiableAt.fun_sum (fun i _=>DifferentiableAt.fun_sum
      (fun l _=>((d v i l).mul (differentiableAt_const (z i))).mul (differentiableAt_const (w l))))
  have K (l : Ix3) : DifferentiableAt ℝ (fun y=>normCutKoszulCov H y a b l) x := by
    let P := fun y=>endMatrixPair (endMatrixDiff H y a) b (endUnitAxis l)
    let Q := fun y=>endMatrixPair (endMatrixDiff H y b) a (endUnitAxis l)
    let T := fun y=>endMatrixPair (endMatrixDiff H y (endUnitAxis l)) a b
    have E : DifferentiableAt ℝ (fun y=>P y+Q y-T y) x :=
      ((m a b (endUnitAxis l)).add (m b a (endUnitAxis l))).sub (m (endUnitAxis l) a b)
    have E' : DifferentiableAt ℝ (fun y=>(P y+Q y-T y)*(2:ℝ)⁻¹) x :=
      E.mul (differentiableAt_const ((2:ℝ)⁻¹))
    simpa only [P,Q,T,normCutKoszulCov,div_eq_mul_inv] using E'
  have q (i l : Ix3) : DifferentiableAt ℝ (fun y=>(H y)⁻¹ i l) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn U H S (fun y Y=>(I y Y).ne_zero) i l
      ).contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp)
  let R (i : Ix3) (y : SpaceModel) := ((H y)⁻¹.mulVec (normCutKoszulCov H y a b)) i
  have D (i : Ix3) : DifferentiableAt ℝ (R i) x := by
    change DifferentiableAt ℝ (fun y=>∑ l : Ix3,(H y)⁻¹ i l*normCutKoszulCov H y a b l) x
    exact DifferentiableAt.fun_sum (fun l _=>(q i l).mul (K l))
  have e : (fun y=>normCutIntrinsicGamma H y a b)=
      (fun y=>∑ i : Ix3,R i y • endUnitAxis i) := by
    funext y
    exact (sum_smul_endUnitAxis (normCutIntrinsicGamma H y a b)).symm
  rw [e]
  exact DifferentiableAt.fun_sum (fun i _=>(D i).smul (differentiableAt_const (endUnitAxis i)))

set_option maxHeartbeats 0 in
theorem c30rLead14_differentiation_of_the_real_shape_field
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x a b : SpaceModel)
    (M : MetricConnectionAt G (j x)) (J : ContDiffAt ℝ 3 j x)
    (N : DifferentiableAt ℝ n x) :
    DifferentiableAt ℝ (fun y=>actualGraphImmersionNativeKField G j n y a b) x := by
  have J₁ := J.fderiv_right (m:=2) (by norm_num)
  have J₂ := J₁.fderiv_right (m:=1) (by norm_num)
  have jd (v : SpaceModel) : DifferentiableAt ℝ (fun y=>fderiv ℝ j y v) x :=
    (J₁.differentiableAt (by decide)).clm_apply (differentiableAt_const v)
  have ea : DifferentiableAt ℝ (fun y=>fderiv ℝ (fderiv ℝ j) y a b) x :=
    ((J₂.differentiableAt (by decide)).clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)
  have gD : DifferentiableAt ℝ (chartGamma G ∘ j) x :=
    DifferentiableAt.comp (g:=chartGamma G) (f:=j) x M.Γ (J.differentiableAt (by decide))
  have eb : DifferentiableAt ℝ (fun y=>chartGamma G (j y) (fderiv ℝ j y a) (fderiv ℝ j y b)) x :=
    ((gD.clm_apply (jd a)).clm_apply (jd b))
  have et : DifferentiableAt ℝ (fun y=>immersionSecond G j y a b) x := ea.add eb
  have md : DifferentiableAt ℝ (fun y=>chartB G (j y)) x :=
    DifferentiableAt.comp (g:=chartB G) (f:=j) x (M.B.differentiableAt (by decide)) (J.differentiableAt (by decide))
  change DifferentiableAt ℝ (fun y=> -chartB G (j y) (n y) (immersionSecond G j y a b)) x
  exact ((md.clm_apply N).clm_apply et).neg

/-- Physical charts have only one actual choice of the tangent-normal
decomposition; write out the full frame at the center of the true
normal chart. -/
theorem c30rLead14_true_normal_chart_frame_is_actually_orthonormal
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (H0 : actualGraphImmersionNativeH G j x=1)
    (unit : chartB G (j x) (n x) (n x)= -1)
    (orth : ∀ a,chartB G (j x) (n x) (fderiv ℝ j x a)=0)
    (M : MetricConnectionAt G (j x)) :
    let e : Ix4→SpaceTimeModel := Fin.cases (n x) (fun i : Ix3=>fderiv ℝ j x (endUnitAxis i))
    ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b := by
  intro e a b
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact unit
    | succ b =>
      simpa only [e,Fin.cases_zero,Fin.cases_succ,normDFrame,Matrix.diagonal_apply,
        Ne.symm (Fin.succ_ne_zero b),if_false] using orth (endUnitAxis b)
  | succ a =>
    cases b using Fin.cases with
    | zero =>
      simpa only [e,Fin.cases_zero,Fin.cases_succ,M.symm ((fderiv ℝ j x) (endUnitAxis a)) (n x),
        normDFrame,Matrix.diagonal_apply,Fin.succ_ne_zero a,if_false] using orth (endUnitAxis a)
    | succ b =>
      change actualGraphImmersionNativeH G j x a b=_
      rw [H0,Matrix.one_apply,normDFrame,Matrix.diagonal_apply]
      simp [normFrameSign,Fin.succ_ne_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_intrinsic_connection_has_its_actual_normal_chart_zero
#print axioms EMClassification.Tod4.c30rLead14_differentiation_of_the_real_intrinsic_connection
#print axioms EMClassification.Tod4.c30rLead14_differentiation_of_the_real_shape_field
#print axioms EMClassification.Tod4.c30rLead14_true_normal_chart_frame_is_actually_orthonormal
