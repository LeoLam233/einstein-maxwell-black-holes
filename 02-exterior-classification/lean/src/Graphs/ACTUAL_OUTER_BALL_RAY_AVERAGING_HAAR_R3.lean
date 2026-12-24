import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_KERNEL_R5
import TOD2_NORM_HARMONIC_TRUE_NEWTON_AFFINE_SCALE_R3
import integration_tod3.RestNewtonActualRadialMoments

/-! Two exact pieces of the genuine convex-ball ray average:
the spatial affine change of variables has Jacobian t³ and its
original line length contributes a further t. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open Tod3.RestNewton
open scoped Topology BigOperators
noncomputable section

def actualOuterHeightRayMap (x : SpaceModel) (t : ℝ) (y : SpaceModel) : SpaceModel :=
  x+t • (y-x)

theorem actualOuterHeight_ray_map_injective (x : SpaceModel) (t : ℝ) (T : 0<t) :
    Injective (actualOuterHeightRayMap x t) := by
  intro a b H
  have Z : t • (a-x)=t • (b-x) := add_left_cancel H
  have F := congrArg (fun z : SpaceModel=>t⁻¹ • z) Z
  simp only [smul_smul,inv_mul_cancel₀ T.ne',one_smul] at F
  simpa only [sub_add_cancel] using congrArg (fun z : SpaceModel=>z+x) F

theorem actualOuterHeight_original_ray_fixed_t_exact_Haar
    (U : Set SpaceModel) (Um : MeasurableSet U) (x : SpaceModel)
    (t : ℝ) (T : 0<t) (Vm : MeasurableSet (actualOuterHeightRayMap x t '' U))
    (g : SpaceModel→ℝ) :
    (∫ y in U,‖y-x‖*g (actualOuterHeightRayMap x t y))=
      (t^4)⁻¹*(∫ z in actualOuterHeightRayMap x t '' U,‖z-x‖*g z) := by
  let A := actualOuterHeightRayMap x t
  let F := U.indicator (fun y=>‖y-x‖*g (A y))
  let Q := (A '' U).indicator (fun z=>‖z-x‖*g z)
  have rq (u : SpaceModel) : A (u+x)=x+t • u := by
    unfold A actualOuterHeightRayMap
    rw [add_sub_cancel_right]
  have h (u : SpaceModel) : F (u+x)=t⁻¹*Q (x+t • u) := by
    have EQ : (u+x∈U)↔x+t • u∈A '' U := by
      rw [←rq]
      constructor
      · intro E
        exact mem_image_of_mem A E
      · rintro ⟨v,V,H⟩
        exact (actualOuterHeight_ray_map_injective x t T H) ▸ V
    by_cases U' : u+x∈U
    · have V' : x+t • u∈A '' U := EQ.mp U'
      unfold F Q
      rw [indicator_of_mem U',indicator_of_mem V',rq,add_sub_cancel_right,
        add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos T]
      field_simp [T.ne']
    · unfold F Q
      rw [indicator_of_notMem U',indicator_of_notMem (fun V'=>U' (EQ.mpr V')),mul_zero]
  have D := Measure.integral_comp_smul_of_nonneg (volume : Measure SpaceModel)
    (fun u=>Q (x+u)) t (hR:=T.le)
  rw [finrank_euclideanSpace_fin] at D
  have Q' : (∫ z : SpaceModel,Q (x+z))=(∫ z : SpaceModel,Q z) :=
    integral_add_left_eq_self (μ:=(volume : Measure SpaceModel)) Q x
  change (∫ u : SpaceModel,Q (x+t • u))=(t^3)⁻¹*(∫ u : SpaceModel,Q (x+u)) at D
  rw [Q'] at D
  rw [←integral_indicator Um,←integral_indicator Vm]
  change (∫ y,F y)=(t^4)⁻¹*∫ z,Q z
  rw [←integral_add_right_eq_self (μ:=(volume : Measure SpaceModel)) F x]
  simp_rw [h]
  rw [integral_const_mul,D]
  field_simp [T.ne']

theorem actualOuterHeight_ray_time_kernel_exact (d L : ℝ) (d₀ : 0<d) (L₀ : 0<L) (D : d≤L) :
    (∫ t in Icc (d/L) 1,d/(t^4))=L^3/(3*d^2)-d/3 := by
  have a : 0<d/L := div_pos d₀ L₀
  have b : d/L≤1 := (div_le_one L₀).mpr D
  have E : (∫ t in Icc (d/L) 1,d/(t^4))=(∫ t in Icc (d/L) 1,d*t^(-4:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t T
    have h : 0<t := a.trans_le T.1
    change d/t^4=d*t^(-4:ℝ)
    rw [show (-4:ℝ)= -(4:ℝ) by norm_num,Real.rpow_neg h.le,
      show t^(4:ℝ)=t^4 from Real.rpow_natCast t 4,div_eq_mul_inv]
  rw [E,integral_const_mul,actual_rest_radial_power_interval_primitive (d/L) 1 (-4) a b (by norm_num)]
  have z : (-4:ℝ)+1= -3 := by norm_num
  rw [z,Real.one_rpow,Real.rpow_neg a.le,show (d/L)^(3:ℝ)=(d/L)^3 from Real.rpow_natCast (d/L) 3]
  field_simp [d₀.ne',L₀.ne']
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_ray_map_injective
#print axioms EMClassification.Tod4.actualOuterHeight_original_ray_fixed_t_exact_Haar
#print axioms EMClassification.Tod4.actualOuterHeight_ray_time_kernel_exact
