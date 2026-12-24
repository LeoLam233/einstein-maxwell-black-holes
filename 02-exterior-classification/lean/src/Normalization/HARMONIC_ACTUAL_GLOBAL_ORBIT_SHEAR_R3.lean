import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Global spatial small-shift inverse, followed by the actual
time translation on each complete original orbit. Neither step
restricts the time parameter or alters the stationary field. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology NNReal
noncomputable section
set_option autoImplicit false

variable {X:Type*} [NormedAddCommGroup X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem norm_actual_rest_spatial_inverse_contraction
    (u:X→X) (q:ℝ≥0) (q1:q<1) (lip:LipschitzWith q u) (y:X) :
    ContractingWith q (fun x=>y-u x) := by
  refine ⟨q1,LipschitzWith.of_dist_le_mul ?_⟩
  intro a b
  rw [dist_eq_norm,show y-u a-(y-u b)=u b-u a by abel,←dist_eq_norm]
  rw [dist_comm (u b) (u a)]
  exact lip.dist_le_mul a b

def normActualRestSpatialInverse (u:X→X) (q:ℝ≥0) (q1:q<1)
    (lip:LipschitzWith q u) (y:X) :=
  (norm_actual_rest_spatial_inverse_contraction u q q1 lip y).fixedPoint (fun x=>y-u x)

theorem norm_actual_rest_spatial_inverse_two_exact_identities
    (u:X→X) (q:ℝ≥0) (q1:q<1) (lip:LipschitzWith q u) :
    let j := normActualRestSpatialInverse u q q1 lip
    (∀ y,j y+u (j y)=y) ∧ ∀x,j (x+u x)=x := by
  let j := normActualRestSpatialInverse u q q1 lip
  constructor
  · intro y
    have E := (norm_actual_rest_spatial_inverse_contraction u q q1 lip y).fixedPoint_isFixedPt
    change y-u (j y)=j y at E
    exact (eq_add_of_sub_eq E).symm
  · intro x
    have V : IsFixedPt (fun z=>x+u x-u z) x := add_sub_cancel_right x (u x)
    exact ((norm_actual_rest_spatial_inverse_contraction u q q1 lip (x+u x)).fixedPoint_unique V).symm

theorem norm_actual_rest_spatial_inverse_all_points_continuous
    (u:X→X) (q:ℝ≥0) (q1:q<1) (lip:LipschitzWith q u) :
    Continuous (normActualRestSpatialInverse u q q1 lip) := by
  have p : 0<1-(q:ℝ) := sub_pos.mpr (by exact_mod_cast q1)
  let K : ℝ≥0 := ⟨(1-(q:ℝ))⁻¹,inv_nonneg.mpr p.le⟩
  refine (show LipschitzWith K (normActualRestSpatialInverse u q q1 lip) from
    LipschitzWith.of_dist_le_mul ?_).continuous
  intro y z
  have D (x:X) : dist (y-u x) (z-u x)≤dist y z := by
    rw [dist_eq_norm,show y-u x-(z-u x)=y-z by abel,←dist_eq_norm]
  have T := (norm_actual_rest_spatial_inverse_contraction u q q1 lip y).fixedPoint_lipschitz_in_map
    (norm_actual_rest_spatial_inverse_contraction u q q1 lip z) D
  change _≤(1-(q:ℝ))⁻¹*dist y z
  exact T.trans_eq (by rw [div_eq_mul_inv,mul_comm])

def normActualRestOrbitShear (u:X→X) (a:X→ℝ) (q:ℝ≥0) (q1:q<1)
    (lip:LipschitzWith q u) (ac:Continuous a) : (ℝ×X) ≃ₜ (ℝ×X) where
  toFun p := (p.1+a p.2,p.2+u p.2)
  invFun p :=
    let j := normActualRestSpatialInverse u q q1 lip p.2
    (p.1-a j,j)
  left_inv p := by
    have H := (norm_actual_rest_spatial_inverse_two_exact_identities u q q1 lip).2 p.2
    dsimp only
    rw [H,add_sub_cancel_right]
  right_inv p := by
    have H := (norm_actual_rest_spatial_inverse_two_exact_identities u q q1 lip).1 p.2
    dsimp only
    rw [H,sub_add_cancel]
  continuous_toFun := (continuous_fst.add (ac.comp continuous_snd)).prodMk
    (continuous_snd.add (lip.continuous.comp continuous_snd))
  continuous_invFun :=
    let cj := (norm_actual_rest_spatial_inverse_all_points_continuous u q q1 lip).comp continuous_snd
    (continuous_fst.sub (ac.comp cj)).prodMk cj

theorem norm_actual_rest_orbit_shear_shifts_same_original_time
    (u:X→X) (a:X→ℝ) (q:ℝ≥0) (q1:q<1) (lip:LipschitzWith q u) (ac:Continuous a)
    (t:ℝ) (p:ℝ×X) :
    normActualRestOrbitShear u a q q1 lip ac (p.1+t,p.2)=
      ((normActualRestOrbitShear u a q q1 lip ac p).1+t,(normActualRestOrbitShear u a q q1 lip ac p).2) := by
  change (p.1+t+a p.2,p.2+u p.2)=(p.1+a p.2+t,p.2+u p.2)
  exact Prod.ext (by ring) rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_spatial_inverse_two_exact_identities
#print axioms EMClassification.normActualRestOrbitShear
#print axioms EMClassification.norm_actual_rest_orbit_shear_shifts_same_original_time
