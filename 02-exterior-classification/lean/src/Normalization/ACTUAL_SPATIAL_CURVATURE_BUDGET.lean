import TOD2_NORM_INTRINSIC_CURVATURE_PRICE_R3
import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! Pay the ordinary coordinate spatial and single-normal
curvature slots from the original h/K data, with no working
stationary-curvature assumption. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 2800000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_true_Codazzi_coordinate_slot_budget
    (h K : SpatialCov2) (x : E) (A B C : ℝ) (B0 : 0≤B)
    (value : ∀i j k,|normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k|≤A)
    (valueK : ∀i j,|K x i j|≤B)
    (dK : ∀i j k,|normCutSpatialPartial (fun y=>K y i j) x k|≤C)
    (i j k : Ix3) :
    |normCutCodazziNormal (normCutIntrinsicGamma h) (fun y=>endMatrixPair (K y))
      x (endUnitAxis i) (endUnitAxis j) (endUnitAxis k)|≤2*C+6*B*A := by
  let e := endUnitAxis
  let L := normCutIntrinsicGamma h
  let d := fun i j k=>normCutSpatialPartial (fun y=>K y i j) x k
  have Kc (a b : Ix3) : (fun y=>endMatrixPair (K y) (e a) (e b))=fun y=>K y a b :=
    funext (fun y=>norm_original_endMatrixPair_ordinary_axes (K y) a b)
  have pair (a b c : Ix3) : |endMatrixPair (K x) (e a) (L x (e b) (e c))|≤3*B*A := by
    rw [norm_endPair_axis_left]
    change |∑l,K x a l*L x (e b) (e c) l|≤_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤∑_l:Ix3,B*A := Finset.sum_le_sum (fun l _=>by
        rw [abs_mul]
        exact mul_le_mul (valueK a l) (value b c l) (abs_nonneg _) B0)
      _ = _ := by simp;ring
  unfold normCutCodazziNormal
  rw [Kc j k,Kc i k]
  change |d j k i-d i k j+endMatrixPair (K x) (e i) (L x (e j) (e k))-
    endMatrixPair (K x) (e j) (L x (e i) (e k))|≤_
  have pp := abs_sub (d j k i) (d i k j)
  have qq := abs_add_le (d j k i-d i k j) (endMatrixPair (K x) (e i) (L x (e j) (e k)))
  refine (abs_sub _ _).trans ?_
  linarith only [pp,qq,dK j k i,dK i k j,pair i j k,pair j i k]

theorem norm_true_lower_intrinsic_coordinate_slot_budget
    (h : SpatialCov2) (x : E) (H A B : ℝ) (H0 : 0≤H) (A0 : 0≤A)
    (hval : ∀i j,|h x i j|≤H)
    (value : ∀i j k,|normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k|≤A)
    (dΓ : ∀d i j k,|fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k)
      x (endUnitAxis d)|≤B)
    (reg : ∀i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) x)
    (i j k l : Ix3) :
    |endMatrixPair (h x) (normCutIntrinsicR (normCutIntrinsicGamma h) x
      (endUnitAxis i) (endUnitAxis j) (endUnitAxis k)) (endUnitAxis l)|≤3*H*(2*B+6*A^2) := by
  rw [norm_cut_matrix_pair_left_slots]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑_m:Ix3,H*(2*B+6*A^2) := Finset.sum_le_sum (fun m _=>by
      rw [abs_mul]
      exact mul_le_mul (hval m l) (norm_cut_intrinsic_coordinate_curvature_price h x A B A0 value dΓ reg i j k m)
        (abs_nonneg _) H0)
    _ = _ := by simp; ring

end
end EMClassification
#print axioms EMClassification.norm_true_Codazzi_coordinate_slot_budget
#print axioms EMClassification.norm_true_lower_intrinsic_coordinate_slot_budget
