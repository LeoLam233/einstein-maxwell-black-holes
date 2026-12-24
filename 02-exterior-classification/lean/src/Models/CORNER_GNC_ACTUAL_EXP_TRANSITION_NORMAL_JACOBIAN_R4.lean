import TOD2_CORNER_GNC_ACTUAL_RECIPROCAL_LINEAR_EQUIV_R2
import TOD2_CORNER_GNC_ACTUAL_SAME_EXP_AXIS_READS
import TOD6_HORIZON_GENERATOR_ACTUAL_CHART_IVP_SMOOTH_R2

/-! The actual transverse-geodesic transition has the reciprocal
normal Jacobian (1/c,c) at the true vertex. The base, the velocity
launch and their exact IFT use the same completed chart. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

def gncActualVertexTransitionBase (q:E→ℝ) (x:E) : E :=
  axisRead 0 x • (q x • eAxis 0)+axisRead 2 x • eAxis 2+axisRead 3 x • eAxis 3

def gncActualVertexTransitionVelocity (U:E→E) (x:E) : E :=
  axisRead 1 x • U x

theorem gnc_actual_true_Exp_transition_launch_jacobian
    (q:E→ℝ) (U:E→E) (p:E) (c:ℝ)
    (A0:axisRead 0 p=0) (B0:axisRead 1 p=0)
    (Q:ContDiffAt ℝ ∞ q p) (V:ContDiffAt ℝ ∞ U p)
    (q0:q p=c⁻¹) (U0:U p=c • eAxis 1) :
    let F:=gncActualVertexTransitionBase q
    let W:=gncActualVertexTransitionVelocity U
    F p=p∧W p=0∧ContDiffAt ℝ ∞ F p∧ContDiffAt ℝ ∞ W p∧
      fderiv ℝ F p+fderiv ℝ W p=gncActualFourQuadrantBoostCL c⁻¹ := by
  intro F W
  have Eq : F p=p := by
    apply PiLp.ext
    intro i
    have a : p 0=0 := A0
    have b : p 1=0 := B0
    fin_cases i
    · simp [F,gncActualVertexTransitionBase,axisRead,eAxis,a]
    · simpa [F,gncActualVertexTransitionBase,axisRead,eAxis] using b.symm
    · simp [F,gncActualVertexTransitionBase,axisRead,eAxis]
    · simp [F,gncActualVertexTransitionBase,axisRead,eAxis]
  have W0 : W p=0 := by simp [W,gncActualVertexTransitionVelocity,B0]
  have Bq : ContDiffAt ℝ ∞ (fun x=>q x • eAxis (0:Ix4)) p := Q.smul contDiffAt_const
  have Ax (i:Ix4) : ContDiffAt ℝ ∞ (fun x=>axisRead i x) p := (axisRead i).contDiff.contDiffAt
  have hF : ContDiffAt ℝ ∞ F p :=
    (((Ax 0).smul Bq).add ((Ax 2).smul contDiffAt_const)).add ((Ax 3).smul contDiffAt_const)
  have hW : ContDiffAt ℝ ∞ W p := (Ax 1).smul V
  have A0D : HasFDerivAt (fun x=>axisRead 0 x • (q x • eAxis 0))
      ((axisRead 0).smulRight (q p • eAxis 0)) p := by
    have h := ((axisRead (0:Ix4)).hasFDerivAt (x:=p)).smul
      (Bq.differentiableAt (by simp)).hasFDerivAt
    simp only [A0,zero_smul,zero_add] at h
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _=>rfl)
  have B0D : HasFDerivAt W ((axisRead 1).smulRight (U p)) p := by
    have h := ((axisRead (1:Ix4)).hasFDerivAt (x:=p)).smul
      (V.differentiableAt (by simp)).hasFDerivAt
    simp only [B0,zero_smul,zero_add] at h
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _=>rfl)
  have S (i:Ix4) : HasFDerivAt (fun x=>axisRead i x • eAxis i) ((axisRead i).smulRight (eAxis i)) p :=
    ((axisRead i).hasFDerivAt (x:=p)).smul_const (eAxis i)
  have D : HasFDerivAt F (((axisRead 0).smulRight (q p • eAxis 0))+
      (axisRead 2).smulRight (eAxis 2)+(axisRead 3).smulRight (eAxis 3)) p :=
    (A0D.add (S 2)).add (S 3)
  refine ⟨Eq,W0,hF,hW,?_⟩
  rw [D.fderiv,B0D.fderiv,q0,U0]
  unfold gncActualFourQuadrantBoostCL
  rw [inv_inv]
  ext x : 1
  simp only [ContinuousLinearMap.smulRight_apply,add_apply,smul_apply,smul_smul]
  rw [mul_comm (axisRead 0 x),mul_comm (axisRead 1 x)]
  abel

theorem gnc_actual_same_vertex_Exp_transition_inverse
    {G:Cov2} {O:Set E} {p:E}
    (A:ActualChartIVP G O p)
    (q:E→ℝ) (U:E→E) (c:ℝ) (C:0<c)
    (A0:axisRead 0 p=0) (B0:axisRead 1 p=0)
    (Q:ContDiffAt ℝ ∞ q p) (V:ContDiffAt ℝ ∞ U p)
    (q0:q p=c⁻¹) (U0:U p=c • eAxis 1) :
    let F:=gncActualVertexTransitionBase q
    let W:=gncActualVertexTransitionVelocity U
    ∃ e:OpenPartialHomeomorph E E,
      (∀ x,e x=A.exp (F x,W x))∧p∈e.source∧p∈e.target∧ContDiffAt ℝ (1+1) e.symm p := by
  intro F W
  obtain ⟨F0,W0,Cf,Cw,D⟩:=gnc_actual_true_Exp_transition_launch_jacobian q U p c A0 B0 Q V q0 U0
  let J:=gncActualFourQuadrantBoostEquiv c⁻¹ (inv_ne_zero C.ne')
  have eq : fderiv ℝ F p+fderiv ℝ W p=J.toContinuousLinearMap :=
    D.trans (gnc_actual_four_quadrant_boost_equiv_reads_same_map _ _).symm
  exact A.exp_launch_local_inverse F W (Cf.of_le (by simp)) (Cw.of_le (by simp)) F0 W0 J eq

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_true_Exp_transition_launch_jacobian
#print axioms EMClassification.WedgeEdge.gnc_actual_same_vertex_Exp_transition_inverse
