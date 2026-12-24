import integration_tod3.RestActualJointSourceCoefficientSmooth
import integration_tod3.RestActualMetricSmoothUniform
import integration_tod3.RestActualSpatialInverseEllipticity

/-! A single small zeroth-order metric ball furnishes the
uniform constants of the same principal part and all same
quadratic physical sources. The radius is fixed before
the choice of far annulus. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Metric Filter Tod4 SpinClifford
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev RestJointCoefficientSlot :=
  Sum (Ix3 × Ix3) (RestPhysicalComponent × RestSpatialJetIndex × RestSpatialJetIndex)

def restActualJointCoefficientFamily (s : ℝ) (i : RestJointCoefficientSlot)
    (G : RestMetricMatrix) : ℝ :=
  Sum.elim (fun ab=>restSpatialBlock (G⁻¹) ab.1 ab.2)
    (fun k=>restPhysicalNativeCoefficient s k.1 k.2.1 k.2.2 G) i

theorem rest_actual_joint_coefficient_family_smooth
    (s : ℝ) (i : RestJointCoefficientSlot) :
    RestSmoothCoefficient (restActualJointCoefficientFamily s i) := by
  cases i with
  | inl ab => exact restTimelike_inverse_entry_smooth ab.1.succ ab.2.succ
  | inr k => exact rest_actual_all_native_sources_coefficients_smooth s k.1 k.2.1 k.2.2

structure RestActualUniformCoefficientPack (s δ K : ℝ) : Prop where
  domain : closedBall originalRestFlatMetric δ ⊆ restTimelikeCoefficientDomain
  magnitude : ∀ i,∀ G∈closedBall originalRestFlatMetric δ,|restActualJointCoefficientFamily s i G|≤K
  increment : ∀ i,∀ G∈closedBall originalRestFlatMetric δ,∀ G'∈closedBall originalRestFlatMetric δ,
    |restActualJointCoefficientFamily s i G-restActualJointCoefficientFamily s i G'|≤K*‖G-G'‖
  ellipticity : ∀ G∈closedBall originalRestFlatMetric δ,∀ v : SpaceModel,
    (1/2:ℝ)*‖v‖^2≤spinPhysicalQuadratic (restSpatialBlock (G⁻¹)) (fun i=>v i)

theorem rest_actual_same_physics_uniform_metric_ball (s : ℝ) :
    ∃ δ>0,∃ K≥1,RestActualUniformCoefficientPack s δ K := by
  have hη : originalRestFlatMetric∈restTimelikeCoefficientDomain := by
    rw [←rest_actual_eta_equals_original_flat]
    exact rest_actual_eta_is_timelike
  obtain ⟨r,r0,K,K0,D,S,L⟩ := rest_actual_finite_smooth_coefficients_uniform
    restTimelikeCoefficientDomain restTimelikeCoefficientDomain_open
    (restActualJointCoefficientFamily s) (rest_actual_joint_coefficient_family_smooth s)
    originalRestFlatMetric hη
  let B := K+1
  have B1 : 1≤B := by unfold B; linarith only [K0]
  have B0 : 0<B := zero_lt_one.trans_le B1
  let δ := min r (1/(18*B))
  have δ0 : 0<δ := lt_min r0 (by positivity)
  have sub : closedBall originalRestFlatMetric δ⊆closedBall originalRestFlatMetric r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hC : originalRestFlatMetric∈closedBall originalRestFlatMetric δ := mem_closedBall_self δ0.le
  have Z (G : RestMetricMatrix) (hG : G∈closedBall originalRestFlatMetric δ) :
      K*‖G-originalRestFlatMetric‖≤1/18 := by
    have hD : ‖G-originalRestFlatMetric‖≤δ := by simpa only [mem_closedBall,dist_eq_norm] using hG
    calc
      _≤B*‖G-originalRestFlatMetric‖ :=
        mul_le_mul_of_nonneg_right (by unfold B; linarith) (norm_nonneg _)
      _≤B*(1/(18*B)) := mul_le_mul_of_nonneg_left (hD.trans (min_le_right _ _)) B0.le
      _=_ := by field_simp [B0.ne']
  refine ⟨δ,δ0,B,B1,⟨sub.trans D,?_,?_,?_⟩⟩
  · intro i G hG
    exact (S i G (sub hG)).trans (by unfold B; linarith)
  · intro i G hG G' hG'
    exact (L i G (sub hG) G' (sub hG')).trans
      (mul_le_mul_of_nonneg_right (by unfold B; linarith) (norm_nonneg _))
  · intro G hG v
    apply rest_actual_spatial_coercivity_from_entry_price
    intro a b
    have E := (L (Sum.inl (a,b)) G (sub hG) originalRestFlatMetric (sub hC)).trans (Z G hG)
    change |(G⁻¹) a.succ b.succ-((originalRestFlatMetric)⁻¹) a.succ b.succ|≤1/18 at E
    rwa [rest_actual_flat_inverse_is_flat,rest_original_flat_spatial_slot] at E

#print axioms rest_actual_joint_coefficient_family_smooth
#print axioms rest_actual_same_physics_uniform_metric_ball
end
end EMClassification.Tod3.RestHarmonic