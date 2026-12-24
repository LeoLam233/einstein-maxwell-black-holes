import TOD2_NORM_INTRINSIC_SPLIT_R3
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

/-! Small independent head for the actual h-derived connection germ. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1650000
local notation "E" => SpaceModel

theorem norm_cut_intrinsic_connection_actual_smooth_at (h : SpatialCov2) (O : Set E)
    (ho : IsOpen O) (hs : ∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (inv : ∀y∈O,IsUnit (h y).det) (x U V : E) (hx : x∈O) :
    ContDiffAt ℝ ∞ (fun y=>normCutIntrinsicGamma h y U V) x := by
  have dh (a b : Ix3) (A : E) :
      ContDiffAt ℝ ∞ (fun y=>(endMatrixDiff h y A) a b) x :=
    (((hs a b).contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have K (A B C : E) : ContDiffAt ℝ ∞ (fun y=>endMatrixPair (endMatrixDiff h y A) B C) x := by
    unfold endMatrixPair
    apply ContDiffAt.sum
    intro a _
    apply ContDiffAt.sum
    intro b _
    exact ((dh a b A).mul contDiffAt_const).mul contDiffAt_const
  have k (a : Ix3) : ContDiffAt ℝ ∞ (fun y=>normCutKoszulCov h y U V a) x :=
    (((K U V (endUnitAxis a)).add (K V U (endUnitAxis a))).sub
      (K (endUnitAxis a) U V)).div_const 2
  have L (a : Ix3) : ContDiffAt ℝ ∞ (fun y=>normCutIntrinsicGamma h y U V a) x := by
    change ContDiffAt ℝ ∞ (fun y=>∑ b,((h y)⁻¹) a b*normCutKoszulCov h y U V b) x
    apply ContDiffAt.sum
    intro b _
    exact ((actualMatrix_inverse_coefficient_contDiffOn O h hs
      (fun y hy=>(inv y hy).ne_zero) a b).contDiffAt (ho.mem_nhds hx)).mul (k b)
  have e : (fun y=>normCutIntrinsicGamma h y U V)=
      fun y=>∑ a,(normCutIntrinsicGamma h y U V a) • endUnitAxis a :=
    funext (fun y=>(sum_smul_endUnitAxis (normCutIntrinsicGamma h y U V)).symm)
  rw [e]
  exact ContDiffAt.sum (fun a _=>(L a).smul contDiffAt_const)

end
end EMClassification
#print axioms EMClassification.norm_cut_intrinsic_connection_actual_smooth_at
