import TOD2_NORM_ACTUAL_COLLAR_PULLED_MAXWELL_CLOSED
import TOD2_NORM_ACTUAL_HODGE_PHASE_COEFFICIENTS_R5
import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the exact original Maxwell contraction
covectors in a fixed native chart. This raises the genuine
primitive to C² for the final disk Stokes integral. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4710
set_option maxHeartbeats 4200000
local notation "V4" => SpaceTimeModel

private theorem norm_actual_CDAt_finset_sum_vector
    {E V I:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x:E) (t:Finset I) (f:I→E→V) (h:∀i∈t,ContDiffAt ℝ 1 (f i) x) :
    ContDiffAt ℝ 1 (fun y=>∑i∈t,f i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffAt_const (c:=(0:V)))
  | @insert a F na ih =>
    simp only [Finset.sum_insert na]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

theorem norm_actual_Cov2ChartB_contracted_C1
    (G:Cov2) (V:V4→V4) (x:V4)
    (h:∀i j,ContDiffAt ℝ ∞ (fun y=>G y i j) x) (v:ContDiffAt ℝ 1 V x) :
    ContDiffAt ℝ 1 (fun y=>chartB G y (V y)) x := by
  let P := fun j:Ix4=>fun y:V4=>∑i:Ix4,V y i*G y i j
  let C := fun y:V4=>∑j:Ix4,P j y • axisRead j
  have eq : (fun y=>chartB G y (V y))=C := by
    funext y
    refine norm_chart_covector_eq_from_axes (fun z=>chartB G z (V z)) C y (fun i=>?_ )
    rw [chartB_argRightAxis]
    show P i y=(∑j:Ix4,P j y • axisRead j) (eAxis i)
    simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    have E (j:Ix4) : axisRead j (eAxis i)=if j=i then 1 else 0 := rfl
    simp [E,mul_ite]
  rw [eq]
  have w (i:Ix4) : ContDiffAt ℝ 1 (fun y=>V y i) x := (axisRead i).contDiff.contDiffAt.comp x v
  have p (j:Ix4) : ContDiffAt ℝ 1 (P j) x :=
    norm_actual_CDAt_finset_sum_vector x Finset.univ _ (fun i _=>(w i).mul ((h i j).of_le (by simp)))
  unfold C
  exact norm_actual_CDAt_finset_sum_vector x Finset.univ _
    (fun j _=>(p j).smul contDiffAt_const)

theorem norm_actual_written_fixed_Hodge_coefficients_CTop_on
    (U : Set V4) (G F:Cov2) (s:ℝ)
    (hg:∀i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (hf:∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) U)
    (det:∀y∈U,(G y).det<0) :
    ∀i j,ContDiffOn ℝ ∞ (fun y=>writtenFixedHodge G F s y i j) U := by
  intro i j
  have a (u v:Ix4) := norm_actual_hodge_coefficient_smooth_on_negative_determinant U G hg det i j u v
  have Q : ContDiffOn ℝ ∞
      (fun y=>s*(∑u:Ix4,∑v:Ix4,normActualHodgeCoefficient (G y) i j u v*F y u v)) U :=
    contDiffOn_const.mul (norm_actual_contDiffOn_finite_sum U Finset.univ _
      (fun u _=>norm_actual_contDiffOn_finite_sum U Finset.univ _
        (fun v _=>(a u v).mul (hf u v))))
  have e (y:V4) :
      writtenFixedHodge G F s y i j=
        s*(∑u:Ix4,∑v:Ix4,normActualHodgeCoefficient (G y) i j u v*F y u v) := by
    rw [←norm_actual_hodge_same_input_two_form_linear_coefficients (G y) (F y) i j,
      writtenFixedHodge_eq_physical]
    unfold physicalPointDual signedHodgeMatrix
    ring
  exact Q.congr (fun y _=> e y)

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_real_fixed_original_Maxwell_forms_C1
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (x:V4)
    (hx:x∈(extChartAt STModel p).target) (s:ℝ) :
    let V := writtenGenerator H.flow p
    let F := coordTensor H.F p
    let G := writtenFixedHodge (coordTensor H.g p) F s
    ContDiffAt ℝ 1 (fun y=>chartB F y (V y)) x ∧
      ContDiffAt ℝ 1 (fun y=>chartB G y (V y)) x := by
  intro V F G
  let U := (extChartAt STModel p).target
  have O : IsOpen U := isOpen_extChartAt_target p
  have hg := actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p
  have hF := actualWrittenMetric_coefficient_contDiffOn H.F H.F_smooth p
  have hG := norm_actual_written_fixed_Hodge_coefficients_CTop_on U _ F s hg hF
    (fun z hz=>actualWritten_lorentz_det_negative H.g H.lorentz p hz)
  have J : ContDiffAt ℝ 1 V x := (H.norm_original_true_written_killing p hx).1.of_le (by decide)
  exact ⟨norm_actual_Cov2ChartB_contracted_C1 F V x (fun i j=>(hF i j).contDiffAt (O.mem_nhds hx)) J,
    norm_actual_Cov2ChartB_contracted_C1 G V x (fun i j=>(hG i j).contDiffAt (O.mem_nhds hx)) J⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_Cov2ChartB_contracted_C1
#print axioms EMClassification.norm_actual_written_fixed_Hodge_coefficients_CTop_on
#print axioms EMClassification.ClassificationInput.norm_real_fixed_original_Maxwell_forms_C1
