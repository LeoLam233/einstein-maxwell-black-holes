import C30RSeatEndsTheRealPositiveQuadrantMapsIntoTheSameFourDimensionalSpacetimeAsAnImmersionWithItsOwnExactPhysicalPositiveKillingPeriodR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
 [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "MΩ" => 𝓘(ℝ,Ω)

/-- A common oriented material Gaussian arm was built using ONE global
positive affine gauge over its entire set of labels. The only recharting
inside that arm is therefore the real label chart transition. At nonzero
time the two normal coordinates change by reciprocal boosts and the
label is transformed by its own actual stationary angular flow. -/
def originalGaussianMovingArmChange (κ s:ℝ)(P:ℝ→C→C)(x y:C)(z:E):E:=
  let angleValue:Ω:=(z 2,z 3);let h:Ω:=chartAt Ω y (P s ((chartAt Ω x).symm angleValue))
  (Real.exp (κ*s)*z 0) • eAxis 0+(z 1/Real.exp (κ*s)) • eAxis 1+h.1 • eAxis 2+h.2 • eAxis 3

theorem actual_material_arm_change_has_its_literal_four_columns_of_position (κ s:ℝ)(P:ℝ→C→C)(x y:C)(z:E):
    let v:=originalGaussianMovingArmChange κ s P x y z
    v 0=Real.exp (κ*s)*z 0 ∧ v 1=z 1/Real.exp (κ*s) ∧
      (v 2,v 3)=chartAt Ω y (P s ((chartAt Ω x).symm (z 2,z 3))):=by
  intro v;simp [v,originalGaussianMovingArmChange,eAxis]

theorem the_native_time_dependent_normal_and_angular_transition_on_an_entire_common_arm_is_jointly_smooth_even_at_the_missing_corner
    (κ:ℝ)(P:ℝ→C→C)(ps:ContMDiff (RModel.prod MΩ) MΩ ∞ (fun a:ℝ×C=>P a.1 a.2))
    (x y:C)(u:ℝ×E)(h₁:(u.2 2,u.2 3)∈(chartAt Ω x).target)
    (h₂:P u.1 ((chartAt Ω x).symm (u.2 2,u.2 3))∈(chartAt Ω y).source):
    ContDiffAt ℝ ∞ (fun a:ℝ×E=>originalGaussianMovingArmChange κ a.1 P x y a.2) u:=by
  let angleValue:=fun a:ℝ×E=>(a.2 2,a.2 3)
  let q:=fun a:ℝ×E=>(chartAt Ω x).symm (angleValue a)
  let h:=fun a:ℝ×E=>chartAt Ω y (P a.1 (q a))
  have ow:ContDiff ℝ ∞ angleValue:=by
    change ContDiff ℝ ∞ (fun a:ℝ×E=>(axisRead 2 a.2,axisRead 3 a.2));fun_prop
  have qd:ContMDiffAt 𝓘(ℝ,ℝ×E) MΩ ∞ q u:=
    ((contMDiffOn_chart_symm (I:=MΩ) (x:=x)).contMDiffAt ((chartAt Ω x).open_target.mem_nhds h₁)).comp u (contMDiffAt_iff_contDiffAt.mpr ow.contDiffAt)
  have sd:ContMDiffAt 𝓘(ℝ,ℝ×E) RModel ∞ Prod.fst u:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have pd:ContMDiffAt 𝓘(ℝ,ℝ×E) MΩ ∞ (fun a:ℝ×E=>P a.1 (q a)) u:=(ps _).comp u (sd.prodMk qd)
  have hd:ContDiffAt ℝ ∞ h u:=contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_chart (I:=MΩ) (x:=y)).contMDiffAt ((chartAt Ω y).open_source.mem_nhds h₂)).comp u pd)
  change ContDiffAt ℝ ∞ (fun a:ℝ×E=>(Real.exp (κ*a.1)*axisRead 0 a.2) • eAxis 0+
    (axisRead 1 a.2/Real.exp (κ*a.1)) • eAxis 1+(h a).1 • eAxis 2+(h a).2 • eAxis 3) u
  fun_prop (disch:=first | positivity | assumption)

/-- The direct and composite maps are the same on the same label,
regardless of whether two DIFFERENT abstract labels have identical
ambient events. This comparison is entirely valid on both closed axes. -/
theorem the_actual_two_normal_chart_transitions_on_one_material_arm_have_the_true_additive_time_composition_and_zero_time_identity
    (κ:ℝ)(P:ℝ→C→C)(p0:∀b,P 0 b=b)(pg:∀s t b,P (s+t) b=P s (P t b))
    (x y w:C)(s t:ℝ)(z:E)(hx:(z 2,z 3)∈(chartAt Ω x).target)
    (hy:P t ((chartAt Ω x).symm (z 2,z 3))∈(chartAt Ω y).source):
    originalGaussianMovingArmChange κ s P y w (originalGaussianMovingArmChange κ t P x y z)=
       originalGaussianMovingArmChange κ (s+t) P x w z ∧
    originalGaussianMovingArmChange κ 0 P x x z=z:=by
  let v:=originalGaussianMovingArmChange κ t P x y z
  obtain ⟨A,B,θ⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ t P x y z
  obtain ⟨C,D,η⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ s P y w v
  obtain ⟨E₀,E₁,Eθ⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ (s+t) P x w z
  obtain ⟨K,L,φ⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ 0 P x x z
  change (v 2,v 3)=_ at θ
  rw [θ,(chartAt Ω y).left_inv hy,←pg] at η
  rw [p0,(chartAt Ω x).right_inv hx] at φ
  have ev:Real.exp (κ*(s+t))=Real.exp (κ*s)*Real.exp (κ*t):=by rw [mul_add,Real.exp_add]
  constructor
  · change originalGaussianMovingArmChange κ s P y w v=_
    ext i;fin_cases i
    · change (originalGaussianMovingArmChange κ s P y w v) 0=(originalGaussianMovingArmChange κ (s+t) P x w z) 0
      rw [C,E₀,A,ev];ring
    · change (originalGaussianMovingArmChange κ s P y w v) 1=(originalGaussianMovingArmChange κ (s+t) P x w z) 1
      rw [D,E₁,B,ev];field_simp
    · exact congrArg Prod.fst (η.trans Eθ.symm)
    · exact congrArg Prod.snd (η.trans Eθ.symm)
  · ext i;fin_cases i
    · simpa using K
    · simpa using L
    · exact congrArg Prod.fst φ
    · exact congrArg Prod.snd φ

/-- Both sides use the same actual exponential J with the same
longitudinal origin/scale, not unrelated immersions. Thus agreement is
an equality of true points on the entire common positive wedge, with
no topological continuation around the artificial zero section. -/
theorem the_two_positive_realizations_of_the_same_physical_Gaussian_arm_at_a_moving_angle_differ_by_exactly_the_given_actual_stationary_isometry
    {M:Type*}(J:ℝ→ℝ×C→M)(Flow:ℝ→M→M)(P:ℝ→C→C)(κ:ℝ)(kk:κ≠0)
    (x y:C)(s:ℝ)(z:E)(hA:0<z 0)(target:P s ((chartAt Ω x).symm (z 2,z 3))∈(chartAt Ω y).source)
    (real:J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,P s ((chartAt Ω x).symm (z 2,z 3)))=
      Flow s (J (κ*z 0*z 1/2) (Real.log (z 0)/κ,(chartAt Ω x).symm (z 2,z 3)))):
    let phys:=fun (u:C)(b:E)=>J (κ*b 0*b 1/2) (Real.log (b 0)/κ,(chartAt Ω u).symm (b 2,b 3))
    phys y (originalGaussianMovingArmChange κ s P x y z)=Flow s (phys x z):=by
  intro phys
  let v:=originalGaussianMovingArmChange κ s P x y z
  obtain ⟨A,B,θ⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ s P x y z
  let a:=Real.exp (κ*s)
  have ap:0<a:=Real.exp_pos _
  have vρ:κ*v 0*v 1/2=κ*z 0*z 1/2:=by rw [A,B];field_simp
  have vτ:Real.log (v 0)/κ=Real.log (z 0)/κ+s:=by rw [A,Real.log_mul (Real.exp_ne_zero _) hA.ne',Real.log_exp];field_simp [kk];ring
  change J (κ*v 0*v 1/2) (Real.log (v 0)/κ,(chartAt Ω y).symm (v 2,v 3))=_
  rw [vρ,vτ,θ,(chartAt Ω y).left_inv target]
  exact real
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_time_dependent_normal_and_angular_transition_on_an_entire_common_arm_is_jointly_smooth_even_at_the_missing_corner
#print axioms EMClassification.C30RSeatEnds.the_actual_two_normal_chart_transitions_on_one_material_arm_have_the_true_additive_time_composition_and_zero_time_identity
#print axioms EMClassification.C30RSeatEnds.the_two_positive_realizations_of_the_same_physical_Gaussian_arm_at_a_moving_angle_differ_by_exactly_the_given_actual_stationary_isometry
