import TOD2_NORM_PHYSICAL_FAR_CONE_READ_R5

/-! The same h-inverse used to raise T's spatial components
tends to the identity at the original AF rate. This is needed
ONLY at the limiting cone, never for a pointwise flat cone claim. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4020
set_option maxHeartbeats 2150000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_inverse_near_identity_price (h : Matrix Ix3 Ix3 ℝ)
    (unit : IsUnit h.det) (A B : ℝ) (A0 : 0≤A)
    (hb : ∀i j,|h i j-(if i=j then 1 else 0)|≤B)
    (hi : ∀i j,|h⁻¹ i j|≤A) (i j : Ix3) :
    |h⁻¹ i j-(if i=j then 1 else 0)|≤3*A*B := by
  have M : h⁻¹-1=h⁻¹*(1-h) := by rw [mul_sub,mul_one,Matrix.nonsing_inv_mul _ unit]
  have eq : h⁻¹ i j-(if i=j then 1 else 0)=
      ∑k,h⁻¹ i k*((if k=j then 1 else 0)-h k j) := by
    have m := congrArg (fun R:Matrix Ix3 Ix3 ℝ=>R i j) M
    simpa only [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply] using m
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑_k:Ix3,A*B := Finset.sum_le_sum (fun k _=>by
      rw [abs_mul,abs_sub_comm ((if k=j then 1 else 0):ℝ)]
      exact mul_le_mul (hi i k) (hb k j) (abs_nonneg _) A0)
    _ = _ := by simp; ring

theorem norm_original_upper_components_expand_same_vector
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N W : F)
    (M : MetricConnectionAt G (j x))
    (hN : chartB G (j x) N N= -1)
    (orth : ∀u,chartB G (j x) N (fderiv ℝ j x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (inv : IsUnit (h x).det) :
    W=∑a:Ix4,(normTrueFrameUpper G j h x N W a) •
      Fin.cases N (fun i=>(fderiv ℝ j x) (endUnitAxis i)) a := by
  rw [Fin.sum_univ_succ]
  change W=(-chartB G (j x) W N) • N+
    ∑ i:Ix3,(normCutRaisedTangential G j h x W i) • (fderiv ℝ j x (endUnitAxis i))
  simp_rw [←map_smul]
  rw [←map_sum,sum_smul_endUnitAxis]
  exact norm_original_frame_raise_actual_components G j h x N W M hN orth eh inv

end
end EMClassification
#print axioms EMClassification.norm_original_inverse_near_identity_price
#print axioms EMClassification.norm_original_upper_components_expand_same_vector
