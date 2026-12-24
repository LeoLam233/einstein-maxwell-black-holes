import C30RLead14AngleGeometryR3
import TOD4_GRAPH_ACTUAL_ANGLE_CONTRACTED_CODAZZI_R2
import TOD2_NORM_ACTUAL_WEINGARTEN

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The coefficients of the real normal derivative in the native
coordinate tangent basis: raise precisely the second shape slot. -/
def c30rLead14TrueRaisedShape (H K : SpatialCov2) (i l : Ix3) (y : SpaceModel) : ℝ :=
  ((H y)⁻¹*(K y).transpose) l i

theorem c30rLead14_true_shape_reads_on_axes
    (K : Matrix Ix3 Ix3 ℝ) (i l : Ix3) :
    endMatrixPair K (endUnitAxis i) (endUnitAxis l)=K i l := by
  rw [norm_endPair_axis_left,Matrix.mulVec,dotProduct]
  have A (j : Ix3) : endUnitAxis l j=(if l=j then 1 else 0) := rfl
  simp only [A,mul_ite,mul_one,mul_zero]
  simp

theorem c30rLead14_true_shape_rows_are_the_same_Weingarten_derivative
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (H K : SpatialCov2)
    (x : SpaceModel) (i : Ix3)
    (M : MetricConnectionAt G (j x)) (J : ContDiffAt ℝ (1+1) j x)
    (N : DifferentiableAt ℝ n x)
    (h : ∀ i l,H x i l=immersionMetric G j x (endUnitAxis i) (endUnitAxis l))
    (d : IsUnit (H x).det)
    (k : ∀ a b,endMatrixPair (K x) a b= -chartB G (j x) (n x) (immersionSecond G j x a b))
    (orth : ∀ᶠ y in 𝓝 x,∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (n y) (n y)= -1) :
    normCutPullNabla G j n x (endUnitAxis i)=
      ∑ l : Ix3,c30rLead14TrueRaisedShape H K i l x • fderiv ℝ j x (endUnitAxis l) := by
  rw [norm_cut_actual_Weingarten_in_original_frame G j n H K x (endUnitAxis i) M J N h d k orth unit]
  let q := normCutShapeOperator H K x (endUnitAxis i)
  change fderiv ℝ j x q=_
  have c (l : Ix3) : q l=c30rLead14TrueRaisedShape H K i l x := by
    change ((H x)⁻¹.mulVec fun b=>endMatrixPair (K x) (endUnitAxis i) (endUnitAxis b)) l=_
    simp_rw [c30rLead14_true_shape_reads_on_axes]
    rfl
  conv_lhs => rw [←sum_smul_endUnitAxis q]
  simp only [map_sum,map_smul,c]

set_option maxHeartbeats 0 in
theorem c30rLead14_zero_induced_metric_jet_preserves_the_actual_shape_derivative
    (H K : SpatialCov2) (x a : SpaceModel) (U : Set SpaceModel) (Uo : IsOpen U) (X : x∈U)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>H y i l) U)
    (d : ∀ y∈U,IsUnit (H y).det)
    (H0 : H x=1) (HD : graphMetricD H x a=0)
    (kd : ∀ i l,DifferentiableAt ℝ (fun y=>K y i l) x)
    (i l : Ix3) :
    c30rLead14TrueRaisedShape H K i l x=K x i l ∧
      DifferentiableAt ℝ (c30rLead14TrueRaisedShape H K i l) x ∧
      fderiv ℝ (c30rLead14TrueRaisedShape H K i l) x a=fderiv ℝ (fun y=>K y i l) x a := by
  let A := fun y=>(H y)⁻¹
  have A0 : A x=1 := by simp [A,H0]
  have A1 : graphMetricD A x a=0 := by
    change graphMetricD (fun y=>(H y)⁻¹) x a=0
    rw [actualGraph_matrix_inverse_first H U Uo S d x a X,HD,mul_zero,zero_mul,neg_zero]
  have AN (b : Ix3) : fderiv ℝ (fun y=>A y l b) x a=0 :=
    congrArg (fun T : Matrix Ix3 Ix3 ℝ=>T l b) A1
  have Ad (b : Ix3) : DifferentiableAt ℝ (fun y=>A y l b) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn U H S
      (fun y Y=>(d y Y).ne_zero) l b).contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp)
  refine ⟨?_,?_,?_⟩
  · change (A x*(K x).transpose) l i=_
    rw [A0,one_mul]; rfl
  · change DifferentiableAt ℝ (fun y=>∑ b : Ix3,A y l b*K y i b) x
    exact DifferentiableAt.fun_sum (fun b _=>(Ad b).mul (kd i b))
  · change fderiv ℝ (fun y=>∑ b : Ix3,A y l b*K y i b) x a=_
    rw [fderiv_fun_sum (𝕜:=ℝ) (u:=Finset.univ) (A:=fun b y=>A y l b*K y i b)
      (fun b _=>(Ad b).mul (kd i b)),_root_.sum_apply]
    have term (b : Ix3) : fderiv ℝ (fun y=>A y l b*K y i b) x a=
        if l=b then fderiv ℝ (fun y=>K y i l) x a else 0 := by
      have der := ((Ad b).hasFDerivAt.fun_mul (kd i b).hasFDerivAt).fderiv
      have row := congrArg (fun f : SpaceModel→L[ℝ]ℝ=>f a) der
      rw [row]
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,AN,mul_zero,add_zero,A0]
      by_cases E : l=b
      · subst b; simp
      · simp [Matrix.one_apply,E]
    simp_rw [term]; simp

/-- The differentiated Weingarten coefficients in a true induced
normal chart are exactly the contracted physical Codazzi Ricci slots.
The differentiated maximal trace comes from actual maximality. -/
theorem c30rLead14_normal_true_raised_shape_has_its_own_Ricci_trace
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel)
    (L : SpaceModel→SpaceModel→SpaceModel→SpaceModel)
    (Bk : SpaceModel→SpaceModel→SpaceModel→ℝ)
    (H : SpatialCov2) (x : SpaceModel) (U : Set SpaceModel) (Uo : IsOpen U) (X : x∈U)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>H y i l) U)
    (d : ∀ y∈U,IsUnit (H y).det)
    (H0 : H x=1) (HD : ∀ a,graphMetricD H x a=0)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (2+1) j x) (hn : DifferentiableAt ℝ n x)
    (hL : ∀ a b,DifferentiableAt ℝ (fun y=>L y a b) x)
    (hK : ∀ a b,DifferentiableAt ℝ (fun y=>Bk y a b) x)
    (split : ∀ᶠ y in 𝓝 x,∀ a b,immersionSecond G j y a b=
      (fderiv ℝ j y) (L y a b)+Bk y a b • n y)
    (orth : ∀ᶠ y in 𝓝 x,∀ u,chartB G (j y) (n y) (fderiv ℝ j y u)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (n y) (n y)= -1)
    (L₀ : ∀ i l : Ix3,L x (endUnitAxis i) (endUnitAxis l)=0)
    (symm : ∀ i l : Ix3,(fun y=>Bk y (endUnitAxis i) (endUnitAxis l))=ᶠ[𝓝 x]
      fun y=>Bk y (endUnitAxis l) (endUnitAxis i))
    (max : (fun y=>((H y)⁻¹*Matrix.of (fun i l=>Bk y (endUnitAxis i) (endUnitAxis l))).trace)=ᶠ[𝓝 x]
      (fun _=>0))
    (e : Ix4→SpaceTimeModel) (e0 : e 0=n x)
    (es : ∀ i : Ix3,e i.succ=fderiv ℝ j x (endUnitAxis i))
    (O : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b) :
    let K : SpatialCov2 := fun y i l=>Bk y (endUnitAxis i) (endUnitAxis l)
    ∀ l : Ix3,(∑ i : Ix3,fderiv ℝ (c30rLead14TrueRaisedShape H K i l) x (endUnitAxis i))=
      normActualHamiltonianRicci G (j x) e 0 l.succ := by
  intro K l
  let z (i : Ix3) := endUnitAxis i
  have tr := c30rLead14_normal_chart_differentiated_shape_trace_from_actual_maximality H K U Uo
    x (z l) X S d H0 (HD _) (fun i l=>hK (z i) (z l)) max
  have C := actualGraph_angle_contracted_codazzi G j n L Bk x z l M near hj hn hL hK split orth unit
    L₀ symm tr e e0 es O
  calc
    _ = ∑ i : Ix3,fderiv ℝ (fun y=>Bk y (z i) (z l)) x (z i) :=
      Finset.sum_congr rfl (fun i _=>
        (c30rLead14_zero_induced_metric_jet_preserves_the_actual_shape_derivative H K x (z i) U Uo X
          S d H0 (HD _) (fun i l=>hK (z i) (z l)) i l).2.2)
    _ = _ := C

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_shape_rows_are_the_same_Weingarten_derivative
#print axioms EMClassification.Tod4.c30rLead14_zero_induced_metric_jet_preserves_the_actual_shape_derivative
#print axioms EMClassification.Tod4.c30rLead14_normal_true_raised_shape_has_its_own_Ricci_trace
