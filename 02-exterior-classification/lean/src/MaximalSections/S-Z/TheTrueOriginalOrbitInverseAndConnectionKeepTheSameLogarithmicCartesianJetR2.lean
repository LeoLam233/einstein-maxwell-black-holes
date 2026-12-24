import C30RTod5TheOriginalHarmonicADMTailPaysTheFourPhysicalRawCoefficientSlotsAndAUniformPositiveOpticalRadiusR3
import TOD4_GRAPH_ACTUAL_OUTER_FLAT_HEIGHT_SOURCE_SAME_GRAPH_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- The true inverse and Christoffel terms are measured in the same
written directions as the original orbit metric; no inverse estimates
of a separately chosen asymptotic frame are required. -/
theorem c30rTod5_the_same_original_orbit_matrix_transfers_its_defect_and_first_derivatives_to_its_true_inverse_and_connection
    (γ:SpatialCov2)(x:SpaceModel)(a b:ℝ)(a0:0≤a)(b0:0≤b)
    (g:∀ᶠ y in 𝓝 x,IsUnit (γ y).det)
    (G:∀i j,DifferentiableAt ℝ (fun y=>γ y i j) x)
    (I:∀i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)
    (bI:∀i j,|((γ x)⁻¹) i j|≤2)
    (L:∀i j,|γ x i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤a)
    (D:∀i j k,|normCutSpatialPartial (fun y=>γ y i j) x k|≤b):
    (∀i j,|((1:Matrix Ix3 Ix3 ℝ) i j)-((γ x)⁻¹) i j|≤6*a) ∧
    (∀i j k,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x k|≤36*b) ∧
    ∀i j k,|normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) k|≤9*b:=by
  let U:Matrix Ix3 Ix3 ℝ:=(γ x)⁻¹
  have ux:U*γ x=1:=Matrix.nonsing_inv_mul _ g.self_of_nhds
  have absSum(f:Ix3→ℝ)(c:ℝ)(H:∀i,|f i|≤c):|∑i:Ix3,f i|≤3*c:=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _=>H i)).trans_eq (by simp))
  have defects:(1-U)=U*(γ x-1):=by rw [Matrix.mul_sub,ux,Matrix.mul_one]
  refine ⟨?_,?_,?_⟩
  · intro i j
    have h:((1:Matrix Ix3 Ix3 ℝ) i j)-U i j=∑k:Ix3,U i k*(γ x k j-(1:Matrix Ix3 Ix3 ℝ) k j):=
      congrArg (fun A:Matrix Ix3 Ix3 ℝ=>A i j) defects
    change |((1:Matrix Ix3 Ix3 ℝ) i j)-U i j|≤_
    rw [h]
    exact (absSum _ (2*a) (fun k=>by
      rw [abs_mul];exact mul_le_mul (bI i k) (L k j) (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  · intro i j k
    let P:Matrix Ix3 Ix3 ℝ:=fun l m=>normCutSpatialPartial (fun y=>γ y l m) x k
    let Q:Matrix Ix3 Ix3 ℝ:=fun l m=>normCutSpatialPartial (fun y=>(γ y)⁻¹ l m) x k
    have E:γ x*Q+P*U=0:=by
      ext l m
      have H:(fun y=>∑n:Ix3,γ y l n*((γ y)⁻¹) n m)=ᶠ[𝓝 x] (fun _=>(1:Matrix Ix3 Ix3 ℝ) l m):=by
        filter_upwards [g] with z hz
        exact congrArg (fun A:Matrix Ix3 Ix3 ℝ=>A l m) (Matrix.mul_nonsing_inv (γ z) hz)
      have HD:∑n:Ix3,normCutSpatialPartial (fun y=>γ y l n*((γ y)⁻¹) n m) x k=0:=by
        change (∑n:Ix3,fderiv ℝ (fun y=>γ y l n*((γ y)⁻¹) n m) x (endUnitAxis k))=0
        let F:=fun n:Ix3=>fun y=>γ y l n*((γ y)⁻¹) n m
        have fs:∀n∈(Finset.univ:Finset Ix3),DifferentiableAt ℝ (F n) x:=fun n _=>(G l n).mul (I n m)
        have D:fderiv ℝ (fun y=>∑n:Ix3,F n y) x=∑n:Ix3,fderiv ℝ (F n) x:=fderiv_fun_sum fs
        change ∑n:Ix3,fderiv ℝ (F n) x (endUnitAxis k)=0
        rw [←ContinuousLinearMap.sum_apply,←D]
        exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis k))
          (H.fderiv_eq.trans (hasFDerivAt_const ((1:Matrix Ix3 Ix3 ℝ) l m) x).fderiv)
      have pr(n:Ix3):normCutSpatialPartial (fun y=>γ y l n*((γ y)⁻¹) n m) x k=
          P l n*U n m+γ x l n*Q n m:=by
        have H:=actual_native_spin_scalar_axis_mul (fun y=>γ y l n) (fun y=>((γ y)⁻¹) n m)
          x k (G l n) (I n m)
        exact H
      simp_rw [pr,Finset.sum_add_distrib] at HD
      exact (add_comm _ _).trans HD
    have qeq:Q= -(U*P*U):=by
      have Z:γ x*Q= -(P*U):=by
        calc
          _ = (γ x*Q+P*U)-P*U:=(add_sub_cancel_right _ _).symm
          _ = _:=by rw [E,zero_sub]
      calc
        _=U*(γ x*Q):=by rw [←mul_assoc,ux,one_mul]
        _=-(U*P*U):=by rw [Z,mul_neg,←mul_assoc]
    change |Q i j|≤36*b
    rw [congrArg (fun A:Matrix Ix3 Ix3 ℝ=>A i j) qeq]
    simp only [Matrix.neg_apply,abs_neg,Matrix.mul_apply]
    exact (absSum _ (12*b) (fun q=>by
      rw [abs_mul]
      have H:|(∑p:Ix3,U i p*P p q)|≤6*b:=
        (absSum _ (2*b) (fun p=>by
          rw [abs_mul];exact mul_le_mul (bI i p) (D p q k) (abs_nonneg _) (by norm_num))).trans_eq (by ring)
      exact (mul_le_mul H (bI q j) (abs_nonneg _) (by positivity)).trans_eq (by ring))).trans_eq (by ring)
  · intro i j k
    exact (norm_original_true_spatial_Christoffel_price γ x 2 b (by norm_num) b0 bI D k i j).trans_eq (by ring)

#print axioms c30rTod5_the_same_original_orbit_matrix_transfers_its_defect_and_first_derivatives_to_its_true_inverse_and_connection
end
end EMClassification.Tod4

