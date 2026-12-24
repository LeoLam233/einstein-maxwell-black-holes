import TOD2_CORNER_GNC_ACTUAL_AFFINE_NORMAL_CONNECTION_RESCALE_R2
import TOD2_CORNER_GNC_ACTUAL_SHEET_NONAFFINITY_R5

/-! The Christoffel covector used in the radial induction is the
true horizon normal connection. Its tangential curl is unchanged
by passing from the same affine generator to Gaussian time. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open EMClassification.Tod3.StationaryRicci
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_radial_pair_reads_the_same_time_component
    (f h₂ h₃ p q s:SpaceTimeModel→ℝ) (x u:SpaceTimeModel) :
    chartB (gncActualRadialMetric f h₂ h₃ p q s) x u (eAxis 1)=u 0 := by
  rw [chartB_eval]
  have E (i:Ix4) : eAxis (1:Ix4) i=(if i=1 then 1 else 0) := rfl
  have R (i:Ix4) : gncActualRadialMetric f h₂ h₃ p q s x i 1=(if i=0 then 1 else 0) := by
    fin_cases i <;> rfl
  simp [E,mul_ite,R,ite_mul]

theorem gnc_actual_gaussian_generator_normal_covector_is_same_Christoffel
    (f h₂ h₃ p q s:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (i:Ix4) :
    let g:=gncActualRadialMetric f h₂ h₃ p q s
    horizonGeneratorConnectionForm g (fun _=>eAxis 0) x (eAxis 1) (eAxis i)=christoffel g x 0 i 0 := by
  intro g
  unfold horizonGeneratorConnectionForm
  rw [chartCovariantVectorSlot_apply]
  have D : fderiv ℝ (fun _:SpaceTimeModel=>eAxis 0) x=0 :=
    congrFun (show fderiv ℝ (fun _:SpaceTimeModel=>eAxis 0)=0 from fderiv_const (eAxis 0)) x
  rw [D,_root_.zero_apply,zero_add]
  rw [gnc_actual_radial_pair_reads_the_same_time_component,gnc_actual_radial_pair_reads_the_same_time_component]
  have C : chartGamma g x (eAxis i) (eAxis 0) 0=christoffel g x 0 i 0 := by
    rw [chartGamma_coord]
    have E (a b:Ix4) : eAxis a b=if b=a then 1 else 0 := rfl
    simp [E,mul_ite]
  rw [C]
  simp [eAxis]

theorem gnc_actual_affine_normal_connection_exact_in_gaussian_chart
    (f h₂ h₃ p q s:SpaceTimeModel→ℝ) (κ:ℝ) (x:SpaceTimeModel) (i:Ix4) :
    let g:=gncActualRadialMetric f h₂ h₃ p q s
    let L:=fun x=>Real.exp (-κ*axisRead 0 x) • eAxis 0
    horizonGeneratorConnectionForm g L x (eAxis 1) (eAxis i)=
      christoffel g x 0 i 0-κ*axisRead 0 (eAxis i) := by
  intro g L
  have N : chartB g x (eAxis 0) (eAxis 1)≠0 := by
    rw [gnc_actual_radial_pair_reads_the_same_time_component]
    simp [eAxis]
  rw [gnc_actual_fixed_exponential_affine_normal_connection g (fun _=>eAxis 0) κ x
    (eAxis 1) (eAxis i) (differentiableAt_const _) N,
    gnc_actual_gaussian_generator_normal_covector_is_same_Christoffel]

theorem gnc_actual_affine_normal_curl_is_the_C30R_Christoffel_curl
    (f h₂ h₃ p q s:SpaceTimeModel→ℝ) (κ:ℝ) (x:SpaceTimeModel)
    (i j:Ix4) :
    let g:=gncActualRadialMetric f h₂ h₃ p q s
    let L:=fun x=>Real.exp (-κ*axisRead 0 x) • eAxis 0
    let η:=fun k z=>horizonGeneratorConnectionForm g L z (eAxis 1) (eAxis k)
    (∀k,DifferentiableAt ℝ (fun z=>christoffel g z 0 k 0) x) →
    chartPartial (η j) x i-chartPartial (η i) x j=
      chartPartial (fun z=>christoffel g z 0 j 0) x i-
        chartPartial (fun z=>christoffel g z 0 i 0) x j := by
  intro g L η D
  have E (k:Ix4) : η k=(fun z=>christoffel g z 0 k 0-κ*axisRead 0 (eAxis k)) :=
    funext (fun z=>gnc_actual_affine_normal_connection_exact_in_gaussian_chart f h₂ h₃ p q s κ z k)
  have Q (k a:Ix4) : chartPartial (η k) x a=chartPartial (fun z=>christoffel g z 0 k 0) x a := by
    rw [E]
    unfold chartPartial
    rw [((D k).hasFDerivAt.sub_const (κ*axisRead 0 (eAxis k))).fderiv]
  rw [Q,Q]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_gaussian_generator_normal_covector_is_same_Christoffel
#print axioms EMClassification.WedgeEdge.gnc_actual_affine_normal_curl_is_the_C30R_Christoffel_curl

