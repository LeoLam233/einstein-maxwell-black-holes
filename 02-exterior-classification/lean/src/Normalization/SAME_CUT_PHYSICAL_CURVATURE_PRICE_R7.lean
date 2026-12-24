import TOD2_NORM_ACTUAL_SPATIAL_CURVATURE_BUDGET
import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM
import TOD2_NORM_SAME_CUT_COORDINATE_SLOT_IDENTITIES_R3

/-! Same-field Gauss and Codazzi receive the coordinate h/K
prices and pay both families of actual spacetime components.
No Weyl bound or Maxwell derivative is used here. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1550000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_same_cut_Gauss_Codazzi_coord_price
    (G : Cov2) (j N : E→F) (h K : SpatialCov2) (x : E)
    (M : MetricConnectionAt G (j x)) (D : OriginalCutGeomGerm G j N h K x)
    (S A B K₀ DK : ℝ) (S0 : 0≤S) (A0 : 0≤A) (K0 : 0≤K₀)
    (hval : ∀i j,|h x i j|≤S)
    (gval : ∀i j k,|normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k|≤A)
    (dg : ∀d i j k,|fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k)
      x (endUnitAxis d)|≤B)
    (kval : ∀i j,|K x i j|≤K₀)
    (dk : ∀i j k,|normCutSpatialPartial (fun y=>K y i j) x k|≤DK) :
    let J := fderiv ℝ j x
    let e := fun i:Ix3=>J (endUnitAxis i)
    (∀a b c d,|normLowerCurvature G (j x) (e a) (e b) (e c) (e d)|≤
      3*S*(2*B+6*A^2)+2*K₀^2) ∧
    (∀a b c,|normLowerCurvature G (j x) (e a) (e b) (e c) (N x)|≤2*DK+6*K₀*A) := by
  intro J e
  let v := endUnitAxis
  have pp (a b c d : Ix3) : |K x a b*K x c d|≤K₀^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (kval a b) (kval c d) (abs_nonneg _) K0
  constructor
  · intro a b c d
    have H := norm_original_cut_Gauss_coordinate_exact G j N h K x M D a b c d
    change |normLowerCurvature G (j x) ((fderiv ℝ j x) (endUnitAxis a)) ((fderiv ℝ j x) (endUnitAxis b))
      ((fderiv ℝ j x) (endUnitAxis c)) ((fderiv ℝ j x) (endUnitAxis d))|≤_
    rw [H]
    refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    exact (add_le_add (add_le_add (norm_true_lower_intrinsic_coordinate_slot_budget h x S A B S0 A0
      hval gval dg (fun a b=>D.regL (v a) (v b)) a b c d) (pp b c a d)) (pp a c b d)).trans_eq (by ring)
  · intro a b c
    have H := norm_original_cut_Codazzi_coordinate_exact G j N h K x M D a b c
    change |normLowerCurvature G (j x) ((fderiv ℝ j x) (endUnitAxis a)) ((fderiv ℝ j x) (endUnitAxis b))
      ((fderiv ℝ j x) (endUnitAxis c)) (N x)|≤_
    rw [H,abs_neg]
    exact norm_true_Codazzi_coordinate_slot_budget h K x A K₀ DK K0 gval kval dk a b c

end
end EMClassification
#print axioms EMClassification.norm_original_same_cut_Gauss_Codazzi_coord_price
