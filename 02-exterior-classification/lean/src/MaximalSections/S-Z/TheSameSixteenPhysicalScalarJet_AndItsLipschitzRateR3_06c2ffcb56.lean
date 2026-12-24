import TOD4_GRAPH_ACTUAL_OUTER_SLOPE_HOLDER_JET_COMPOSITION_R2
import integration_tod3.RestActualTimelikeCoefficientDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Mat" => (Ix4→Ix4→ℝ)

def c30rTod5NativeMetricSlotLinear(i j:Ix4):Mat→L[ℝ]ℝ:=
  (restMatrixEntryLinear i j).mkContinuous 1 (fun B=>by
    change ‖B i j‖≤1*‖B‖
    simpa only [one_mul] using Matrix.norm_entry_le_entrywise_sup_norm B (i:=i) (j:=j))

theorem c30rTod5_the_actual_spatial_basis_rows_bound_the_true_scalar_linear_slot
    (L:V→L[ℝ]ℝ)(a:ℝ)(a0:0≤a)(h:∀k:Ix3,|L (endUnitAxis k)|≤a):
    ‖L‖≤3*a:=by
  apply L.opNorm_le_bound (by positivity)
  intro w
  have e:=congrArg L (sum_smul_endUnitAxis w)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  rw [Real.norm_eq_abs,←e]
  calc
    _≤∑k:Ix3,|w k*L (endUnitAxis k)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_:Ix3,‖w‖*a:=Finset.sum_le_sum (fun k _=>by
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w k)
        (h k) (abs_nonneg _) (norm_nonneg _))
    _=_:=by simp <;> ring

private theorem c30rTod5_actual_matrix_norm_le_from_real_slots (B:Mat)(r:ℝ)(r0:0≤r)
    (p:∀i j:Ix4,|B i j|≤r):‖B‖≤r:=by
  change ‖(fun i:Ix4=>fun j:Ix4=>B i j)‖≤r
  refine (pi_norm_le_iff_of_nonneg r0).mpr (fun i=>(pi_norm_le_iff_of_nonneg r0).mpr ?_)
  intro j
  simpa only [Real.norm_eq_abs] using p i j

/-- The derivative bounds are for the same physical metric
with its full actual Fréchet derivative, not just rates on
a formal index list. Euclidean convexity supplies the Lipschitz
bound of the first derivative without higher geometric data. -/
theorem c30rTod5_the_original_full_matrix_jet_pays_both_uniform_operator_norms_and_true_lipschitz_prices_from_its_own_scalar_slots
    (B:V→Mat)(O:Set V)(Oo:IsOpen O)(Oc:Convex ℝ O)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun x=>B x i j) O)
    (a b:ℝ)(a0:0≤a)(b0:0≤b)
    (A:∀x∈O,∀i j:Ix4,∀k:Ix3,|graphDir (endUnitAxis k) (fun y=>B y i j) x|≤a)
    (D:∀x∈O,∀i j:Ix4,∀k l:Ix3,
      |graphDir (endUnitAxis l) (graphDir (endUnitAxis k) (fun y=>B y i j)) x|≤b):
    ContDiffOn ℝ ∞ B O ∧
    (∀x∈O,‖fderiv ℝ B x‖≤3*a) ∧
    (∀x∈O,∀y∈O,‖B x-B y‖≤(3*a)*‖x-y‖) ∧
    ∀x∈O,∀y∈O,‖fderiv ℝ B x-fderiv ℝ B y‖≤(9*b)*‖x-y‖:=by
  have BS:ContDiffOn ℝ ∞ B O:=by
    change ContDiffOn ℝ ∞ (fun x:V=>fun i:Ix4=>fun j:Ix4=>B x i j) O
    exact contDiffOn_pi.mpr (fun i=>contDiffOn_pi.mpr (S i))
  have Bd(x:V)(X:x∈O):DifferentiableAt ℝ B x:=
    (BS.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
  let L:=c30rTod5NativeMetricSlotLinear
  have slot (x:V)(X:x∈O)(i j:Ix4):
      fderiv ℝ (fun y:V=>B y i j) x=(L i j).comp (fderiv ℝ B x):=
    ((L i j).hasFDerivAt.comp x (Bd x X).hasFDerivAt).fderiv
  have scalar (x:V)(X:x∈O)(i j:Ix4):‖fderiv ℝ (fun y=>B y i j) x‖≤3*a:=
    c30rTod5_the_actual_spatial_basis_rows_bound_the_true_scalar_linear_slot _ a a0 (fun k=>A x X i j k)
  have op (x:V)(X:x∈O):‖fderiv ℝ B x‖≤3*a:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    apply c30rTod5_actual_matrix_norm_le_from_real_slots _ _ (by positivity)
    intro i j
    change |((L i j).comp (fderiv ℝ B x)) z|≤(3*a)*‖z‖
    rw [←slot x X i j,←Real.norm_eq_abs]
    exact ((fderiv ℝ (fun y=>B y i j) x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (scalar x X i j) (norm_nonneg _))
  have dlip (i j:Ix4)(k:Ix3)(x:V)(X:x∈O)(y:V)(Y:y∈O):
      |graphDir (endUnitAxis k) (fun z=>B z i j) x-
        graphDir (endUnitAxis k) (fun z=>B z i j) y|≤(3*b)*‖x-y‖:=by
    let f:=graphDir (endUnitAxis k) (fun z:V=>B z i j)
    have h:ContDiffOn ℝ 1 f O:=
      ((S i j).fderiv_of_isOpen Oo (m:=1) (by simp)).clm_apply contDiffOn_const
    have hd(z:V)(Z:z∈O):DifferentiableAt ℝ f z:=
      (h.contDiffAt (Oo.mem_nhds Z)).differentiableAt one_ne_zero
    have hp(z:V)(Z:z∈O):‖fderiv ℝ f z‖≤3*b:=
      c30rTod5_the_actual_spatial_basis_rows_bound_the_true_scalar_linear_slot _ b b0 (fun l=>D z Z i j k l)
    simpa only [Real.norm_eq_abs,f] using Oc.norm_image_sub_le_of_norm_fderiv_le hd hp Y X
  refine ⟨BS,op,fun x X y Y=>Oc.norm_image_sub_le_of_norm_fderiv_le Bd op Y X,?_⟩
  intro x X y Y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply c30rTod5_actual_matrix_norm_le_from_real_slots _ _ (by positivity)
  intro i j
  let d:=fderiv ℝ (fun w=>B w i j) x-fderiv ℝ (fun w=>B w i j) y
  have Ld:‖d‖≤3*((3*b)*‖x-y‖):=
    c30rTod5_the_actual_spatial_basis_rows_bound_the_true_scalar_linear_slot d _ (by positivity)
      (fun k=>by simpa only [d,ContinuousLinearMap.sub_apply,graphDir] using dlip i j k x X y Y)
  have ev:((fderiv ℝ B x-fderiv ℝ B y) z) i j=d z:=by
    simp only [d,slot x X i j,slot y Y i j,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply] <;> rfl
  rw [ev,←Real.norm_eq_abs]
  exact (d.le_opNorm z).trans (by
    have h:=mul_le_mul_of_nonneg_right Ld (norm_nonneg z)
    nlinarith only [h])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_full_matrix_jet_pays_both_uniform_operator_norms_and_true_lipschitz_prices_from_its_own_scalar_slots
