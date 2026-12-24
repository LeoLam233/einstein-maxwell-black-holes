import TOD2_NORM_SPATIAL_CHRISTOFFEL_DERIV_R5
import TOD2_NORM_FAR_INVERSE_PRICE_R2
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! The actual original-scale AF connection powers, before any
change of frame or search for a rest-frame chart. The h-inverse
derivative is paid from the original derivative of h. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option maxRecDepth 4220
set_option maxHeartbeats 2800000
local notation "E" => SpaceModel

theorem norm_original_near_far_intrinsic_connection_powers (h : SpatialCov2)
    (O : Set E) (hO : IsOpen O) (hs : ∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (inv : ∀y∈O,IsUnit (h y).det)
    (x : E) (hx : x∈O) (r α budget : ℝ) (r1 : 1≤r) (ha : 0<α) (hC : 0≤budget)
    (I : ∀a b,|((h x)⁻¹) a b|≤2)
    (U : ∀a b c,|normCutSpatialPartial (fun y=>h y a b) x c|≤budget*r^(-1-α:ℝ))
    (V : ∀a b c d,|fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z a b) y c)
      x (endUnitAxis d)|≤budget*r^(-2-α:ℝ)) :
    (∀i j k,|normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k|≤9*budget*r^(-1-α:ℝ)) ∧
    (∀d i j k,|fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k)
      x (endUnitAxis d)| ≤ (162 * budget^2 + 9 * budget)*r^(-2-α:ℝ)) := by
  let w := r^(-1-α:ℝ)
  let v := r^(-2-α:ℝ)
  obtain ⟨w0,v0,W⟩ := norm_original_AF_power_products r α r1 ha
  have base (a b : Ix3) : ContDiffAt ℝ (1+1) (fun y=>h y a b) x :=
    ((hs a b).contDiffAt (hO.mem_nhds hx)).of_le (by simp)
  have invD (a b : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x := by
    have Q : ContDiffOn ℝ ∞ (fun y=>((h y)⁻¹) a b) O :=
      actualMatrix_inverse_coefficient_contDiffOn O h hs (fun y hy=>(inv y hy).ne_zero) a b
    exact (Q.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  constructor
  · intro i j k
    exact (norm_original_true_spatial_Christoffel_price h x 2 (budget*w) (by norm_num)
      (mul_nonneg hC w0) I U k i j).trans_eq (by change (9/2:ℝ)*2*(budget*w)=9*budget*w; ring)
  · intro d i j k
    have di : ∀a b,|fderiv ℝ (fun y=>((h y)⁻¹) a b) x (endUnitAxis d)|≤36*(budget*w) :=
      fun a b=>norm_original_far_derivative_inverse_price h O hO hs inv x (endUnitAxis d) hx a b (budget*w)
        I (fun a b=>U a b d)
    have T := norm_original_intrinsic_gamma_derivative_price h x (endUnitAxis d) k i j
      base invD 2 (36*(budget*w)) (budget*w) (budget*v) (by norm_num) (by positivity) I di U
      (fun a b c=>V a b c d)
    refine T.trans ?_
    change (9/2:ℝ)*(36*(budget*w)*(budget*w)+2*(budget*v)) ≤ (162 * budget^2 + 9 * budget)*v
    have W' : 0≤budget^2*(v-w^2) := mul_nonneg (sq_nonneg budget) (sub_nonneg.mpr W)
    nlinarith only [W']

end
end EMClassification
#print axioms EMClassification.norm_original_near_far_intrinsic_connection_powers
