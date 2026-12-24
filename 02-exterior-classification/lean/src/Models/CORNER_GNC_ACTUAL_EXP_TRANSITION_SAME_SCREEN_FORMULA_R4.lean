import TOD2_CORNER_GNC_ACTUAL_EXP_TRANSITION_NORMAL_JACOBIAN_R4
import TOD2_CORNER_GNC_ACTUAL_COMMON_AXIS_RESCALED_TRANSVERSE_R3

/-! Insert the marked transverse velocity fixed by the true old block
metric, rather than prescribing its derivatives at the vertex. The
normal-frame derivative follows from the full W(A,y) expression. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

def gncActualVertexTransitionW
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ) (x:E) : E :=
  let A:=axisRead 0 x/c x
  let v:=fun i:Fin 2=>d i x
  let n:=∑ i:Fin 2,∑j:Fin 2,g i j x*v i*v j
  (-A^2/(4*c x)*n) • eAxis 0+c x • eAxis 1+
    (A/2*v 0) • eAxis 2+(A/2*v 1) • eAxis 3

theorem gnc_actual_true_vertex_transition_W_smooth_and_exact_vertex
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ) (p:E)
    (cp:c p≠0) (A0:axisRead 0 p=0)
    (C:ContDiffAt ℝ ∞ c p) (D:∀i,ContDiffAt ℝ ∞ (d i) p) (G:∀i j,ContDiffAt ℝ ∞ (g i j) p) :
    let U:=gncActualVertexTransitionW c d g
    ContDiffAt ℝ ∞ U p ∧ U p=c p • eAxis 1 := by
  intro U
  let A:=fun x:E=>axisRead 0 x/c x
  let n:=fun x:E=>∑i:Fin 2,∑j:Fin 2,g i j x*d i x*d j x
  have A₁ : ContDiffAt ℝ ∞ A p := (axisRead (0:Ix4)).contDiff.contDiffAt.div C cp
  have N : ContDiffAt ℝ ∞ n p := by
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((G i j).mul (D i)).mul (D j)
  have C4 : ContDiffAt ℝ ∞ (fun x=>4*c x) p := contDiffAt_const.mul C
  have C4p : 4*c p≠0 := mul_ne_zero (by norm_num) cp
  have L : ContDiffAt ℝ ∞ (fun x=>-A x^2/(4*c x)*n x) p :=
    (((A₁.pow 2).neg.div C4 C4p).mul N)
  have h0 : ContDiffAt ℝ ∞ (fun x=>(-A x^2/(4*c x)*n x) • eAxis (0:Ix4)) p :=
    L.smul contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun x=>c x • eAxis (1:Ix4)) p := C.smul contDiffAt_const
  have hx : ContDiffAt ℝ ∞ (fun x=>A x/2) p := A₁.div contDiffAt_const (by norm_num)
  have h2 : ContDiffAt ℝ ∞ (fun x=>(A x/2*d 0 x) • eAxis (2:Ix4)) p := (hx.mul (D 0)).smul contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ (fun x=>(A x/2*d 1 x) • eAxis (3:Ix4)) p := (hx.mul (D 1)).smul contDiffAt_const
  refine ⟨((h0.add h1).add h2).add h3,?_⟩
  simp [U,gncActualVertexTransitionW,A0]

theorem gnc_actual_same_completed_axis_rescaling_Exp_local_transition
    {G:Cov2} {O:Set E} {p:E}
    (A:ActualChartIVP G O p)
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ)
    (C0:0<c p) (A0:axisRead 0 p=0) (B0:axisRead 1 p=0)
    (C:ContDiffAt ℝ ∞ c p) (D:∀i,ContDiffAt ℝ ∞ (d i) p) (Gd:∀i j,ContDiffAt ℝ ∞ (g i j) p) :
    let F:=gncActualVertexTransitionBase (fun x=>(c x)⁻¹)
    let W:=gncActualVertexTransitionVelocity (gncActualVertexTransitionW c d g)
    ∃ e:OpenPartialHomeomorph E E,
      (∀ x,e x=A.exp (F x,W x))∧p∈e.source∧p∈e.target∧
      ContDiffAt ℝ (1+1) e.symm p := by
  obtain ⟨hw,w0⟩:=gnc_actual_true_vertex_transition_W_smooth_and_exact_vertex c d g p C0.ne' A0 C D Gd
  exact gnc_actual_same_vertex_Exp_transition_inverse A (fun x=>(c x)⁻¹)
    (gncActualVertexTransitionW c d g) (c p) C0 A0 B0 (C.inv C0.ne') hw rfl w0

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_true_vertex_transition_W_smooth_and_exact_vertex
#print axioms EMClassification.WedgeEdge.gnc_actual_same_completed_axis_rescaling_Exp_local_transition
