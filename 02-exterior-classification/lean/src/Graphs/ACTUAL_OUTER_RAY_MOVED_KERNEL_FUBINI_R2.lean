import TOD4_GRAPH_ACTUAL_OUTER_RAY_MOVED_KERNEL_JOINT_R2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The exact moving original ray kernel is integrable jointly,
not merely formally iterable. The singular t^-4 is restricted to
the genuine time wedge and the known inverse-square spatial price. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualOuterHeight_time_wedge_same_section_integrable
    (L d : ℝ) (L0 : 0<L) (d0 : 0≤d) (g : ℝ) :
    IntegrableOn (fun t=>actualOuterHeightRayTimeWedge L d t*g) (Ioc (0:ℝ) 1) volume := by
  rcases eq_or_lt_of_le d0 with E|E
  · subst d
    simp [actualOuterHeightRayTimeWedge]
  let V := {t : ℝ | d≤L*t}
  have Vm : MeasurableSet V := measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have T : V∩Ioc (0:ℝ) 1=Icc (d/L) 1 := by
    ext t
    constructor
    · rintro ⟨A,B⟩
      change d≤L*t at A
      exact ⟨(div_le_iff₀ L0).mpr (by simpa only [mul_comm] using A),B.2⟩
    · intro A
      exact ⟨by change d≤L*t; simpa only [mul_comm] using (div_le_iff₀ L0).mp A.1,
        ⟨(div_pos E L0).trans_le A.1,A.2⟩⟩
  have C : ContinuousOn (fun t : ℝ=>d/(t^4)*g) (Icc (d/L) 1) :=
    ((continuousOn_const.div (continuous_id.pow 4).continuousOn (fun t T=>
      pow_ne_zero 4 ((div_pos E L0).trans_le T.1).ne')).mul continuousOn_const)
  unfold actualOuterHeightRayTimeWedge
  have U : (fun t=>V.indicator (fun t=>d/(t^4)) t*g)=V.indicator (fun t=>d/(t^4)*g) := by
    funext t
    by_cases Z : t∈V
    · simp only [indicator_of_mem Z]
    · simp only [indicator_of_notMem Z,zero_mul]
  change Integrable (fun t=>V.indicator (fun t=>d/(t^4)) t*g) (volume.restrict (Ioc (0:ℝ) 1))
  rw [U,integrable_indicator_iff Vm]
  change Integrable (fun t : ℝ=>d/(t^4)*g) ((volume.restrict (Ioc (0:ℝ) 1)).restrict V)
  rw [Measure.restrict_restrict Vm,T]
  exact C.integrableOn_Icc

theorem actualOuterHeight_same_moved_ray_has_fubini_and_inverse_square_price
    (U : Set SpaceModel) (Um : MeasurableSet U)
    (x : SpaceModel) (L : ℝ) (L0 : 0<L) (size : ∀ y∈U,‖y-x‖≤L)
    (g : SpaceModel→ℝ) (G : Measurable g) (pos : ∀ z,0≤g z)
    (IK : Integrable (fun z=>((‖z-x‖)^2)⁻¹*g z)) :
    let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
    let j := actualOuterHeightRayMovedKernel U x g
    Integrable j ((volume : Measure SpaceModel).prod ν) ∧
    (∫ t in Ioc (0:ℝ) 1,∫ z,j (z,t))≤L^3/3*(∫ z,((‖z-x‖)^2)⁻¹*g z) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let j := actualOuterHeightRayMovedKernel U x g
  let A := fun z : SpaceModel=>L^3/3*(((‖z-x‖)^2)⁻¹*g z)
  have jm : Measurable j := actualOuterHeight_moved_ray_actual_kernel_joint_measurable U Um x g G
  have NZ (z : SpaceModel) : ∀ᵐ t ∂ν,0≤j (z,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    exact (actualOuterHeight_moved_ray_same_true_kernel_below_time_wedge U x L size g pos z t T.1).1
  have Jm (z : SpaceModel) : AEStronglyMeasurable (fun t=>j (z,t)) ν :=
    (jm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have P (z : SpaceModel) : ∀ᵐ t ∂ν,j (z,t)≤actualOuterHeightRayTimeWedge L ‖z-x‖ t*g z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    exact (actualOuterHeight_moved_ray_same_true_kernel_below_time_wedge U x L size g pos z t T.1).2
  have W (z : SpaceModel) : Integrable (fun t=>actualOuterHeightRayTimeWedge L ‖z-x‖ t*g z) ν :=
    actualOuterHeight_time_wedge_same_section_integrable L ‖z-x‖ L0 (norm_nonneg _) (g z)
  have S (z : SpaceModel) : Integrable (fun t=>j (z,t)) ν :=
    (W z).mono' (Jm z) (by
      filter_upwards [NZ z,P z] with t N Y
      rw [Real.norm_eq_abs,abs_of_nonneg N]
      exact Y)
  have price (z : SpaceModel) : (∫ t,j (z,t) ∂ν)≤A z := by
    have C := integral_mono_ae (S z) (W z) (P z)
    by_cases D : ‖z-x‖≤L
    · exact C.trans (actualOuterHeight_original_time_wedge_kernel_bound L ‖z-x‖ L0
        (norm_nonneg _) D (g z) (pos z))
    · have E : (fun t=>actualOuterHeightRayTimeWedge L ‖z-x‖ t*g z)=ᵐ[ν] fun _=>0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
        have H : ¬ ‖z-x‖≤L*t :=
          fun h=>D (h.trans (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left T.2 L0.le)))
        simp only [actualOuterHeightRayTimeWedge,
          indicator_of_notMem (show t∉{u : ℝ | ‖z-x‖≤L*u} from H),zero_mul]
      have A0 : 0≤A z := mul_nonneg (by positivity) (mul_nonneg (by positivity) (pos z))
      exact C.trans (by rw [integral_congr_ae E]; simpa only [integral_zero] using A0)
  have normread (z : SpaceModel) : (∫ t,‖j (z,t)‖ ∂ν)=∫ t,j (z,t) ∂ν := by
    apply integral_congr_ae
    filter_upwards [NZ z] with t T
    rw [Real.norm_eq_abs,abs_of_nonneg T]
  have IA : Integrable A := IK.const_mul _
  have mI : AEStronglyMeasurable (fun z=>∫ t,‖j (z,t)‖ ∂ν) volume :=
    jm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have IJ : Integrable j ((volume : Measure SpaceModel).prod ν) := by
    apply (integrable_prod_iff jm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall S,IA.mono' mI (Eventually.of_forall fun z=>?_ )⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),normread z]
    exact price z
  refine ⟨IJ,?_⟩
  have H : (∫ z,∫ t,j (z,t) ∂ν)=(∫ t,(∫ z,j (z,t)) ∂ν) :=
    integral_integral_swap IJ
  change (∫ t,(∫ z,j (z,t)) ∂ν)≤_
  rw [←H,←integral_const_mul]
  exact integral_mono_ae IJ.integral_prod_left IA (Eventually.of_forall price)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_time_wedge_same_section_integrable
#print axioms EMClassification.Tod4.actualOuterHeight_same_moved_ray_has_fubini_and_inverse_square_price
