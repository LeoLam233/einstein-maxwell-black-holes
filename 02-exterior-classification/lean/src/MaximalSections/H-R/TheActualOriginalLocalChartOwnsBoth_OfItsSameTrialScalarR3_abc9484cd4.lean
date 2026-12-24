import C30RTod5TheMeasuredAngularPartitionGivesAllFiveCompactNativeGradientAndDriftWeightsOnTheTrueUnitChartR2
import C30RTod5TheExactOriginalSmoothTrialFunctionHasItsOwnTwoLocalizedClassicalAngularDerivativesInPhysicalL2R5
import C30RTod5TheOriginalMeasuredChartPaysTheBoundedZerothOrderPhysicalAngularDriftInLiteralL2
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

namespace EMClassification.Tod4
open Set Function MeasureTheory
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {Y:Type*} [TopologicalSpace Y][CompactSpace Y][Nonempty Y][ChartedSpace Ω Y]
  [MeasurableSpace Y]

/-- The terms of the native elliptic weak kernel are actual Hilbert
columns of the same global physical smooth scalar. Both principal
columns and both drift columns use the same area density, same
partition and same genuine inverse chart. -/
theorem c30rTod5_one_original_angular_chart_and_its_weighted_measured_reader_pay_two_exact_gradient_and_drift_L2_columns
    (e:OpenPartialHomeomorph Y Ω)(es:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (μ:Measure Y)(ν:Measure Ω)[IsFiniteMeasureOnCompacts ν]
    (back:Ω→Y)(qp:Measure.QuasiMeasurePreserving back ν μ)
    (backRead:back=ᵐ[ν] (e.symm:Ω→Y))
    (L:Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 ν)
    (lv:∀u:Lp ℝ 2 μ,(L u:Ω→ℝ)=ᵐ[ν] fun z=>u (back z))
    (χ ρ a b c h k:Ω→ℝ)
    (χc:Continuous χ)(χk:HasCompactSupport χ)(χs:tsupport χ⊆e.target)
    (ρc:ContinuousOn ρ e.target)(ac:ContinuousOn a e.target)(bc:ContinuousOn b e.target)
    (cc:ContinuousOn c e.target)(hc:ContinuousOn h e.target)(kc:ContinuousOn k e.target)
    (piv:∀x∈e.target,0<a x ∧ 0<c x-(b x)^2/a x) :
    let E:=c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y)
    ∀ (A:E→ₗ[ℝ]Lp ℝ 2 μ)
      (av:∀u:E,(A u:Y→ℝ)=ᵐ[μ] u.val),
    let s:=fun x=>Real.sqrt (χ x*ρ x)
    let P:=fun x v=>s x • c30rTod5ActualScreenEnergyPair (a x) (b x) (c x) v
    let d:=fun (u:E) (x:Ω)=>(fderiv ℝ ((u.val:Y→ℝ)∘e.symm) x (1,0),
                                fderiv ℝ ((u.val:Y→ℝ)∘e.symm) x (0,1))
    let b:=fun (u:E) (x:Ω)=>u.val (e.symm x) • (h x,k x)
    ∃ (G₁ G₂ K₁ K₂:E→ₗ[ℝ]Lp ℝ 2 ν) (C₁ C₂:ℝ),0≤C₁ ∧ 0≤C₂ ∧
       (∀u:E,(G₁ u:Ω→ℝ)=ᵐ[ν] fun x=>(P x (d u x)).1) ∧
       (∀u:E,(G₂ u:Ω→ℝ)=ᵐ[ν] fun x=>(P x (d u x)).2) ∧
       (∀u:E,(K₁ u:Ω→ℝ)=ᵐ[ν] fun x=>(P x (b u x)).1) ∧
       (∀u:E,(K₂ u:Ω→ℝ)=ᵐ[ν] fun x=>(P x (b u x)).2) ∧
       (∀u:E,‖K₁ u‖≤C₁*‖A u‖ ∧ ‖K₂ u‖≤C₂*‖A u‖) ∧
       (∀u:E,(∀y,u.val y=1)→G₁ u=0 ∧ G₂ u=0) := by
  classical
  intro E A av s P du b'
  let p₁:=fun x=>s x*Real.sqrt (a x)
  let p₂:=fun x=>s x*(b x/Real.sqrt (a x))
  let p₃:=fun x=>s x*Real.sqrt (c x-(b x)^2/a x)
  let r₁:=fun x=>s x*(Real.sqrt (a x)*h x+(b x/Real.sqrt (a x))*k x)
  let r₂:=fun x=>s x*(Real.sqrt (c x-(b x)^2/a x)*k x)
  obtain ⟨p1,p2,p3,r1,r2⟩:=
    c30rTod5_the_true_physical_partition_produces_continuous_compact_weights_for_both_gradient_and_drift_L2_columns
     e.target e.open_target χ ρ a b c h k χc χk χs ρc ac bc cc hc kc piv
  have p1' : C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) p₁:=p1
  have p2' : C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) p₂:=p2
  have p3' : C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) p₃:=p3
  have r1' : C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) r₁:=r1
  have r2' : C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) r₂:=r2
  have zeroK:HasCompactSupport (fun _ : Ω=>(0:ℝ)):=by simp [HasCompactSupport]
  have zeroS:tsupport (fun _ : Ω=>(0:ℝ))⊆e.target:=by simp
  obtain ⟨G₁,g₁,g₁z⟩:=
    c30rTod5_the_two_weighted_native_coordinate_derivatives_of_one_original_smooth_angular_trial_are_actual_L2_linear_readers
       e es ν p₁ p₂ p1'.continuous p2'.continuous p1'.compact p2'.compact
         (p1'.within.trans χs) (p2'.within.trans χs)
  obtain ⟨G₂,g₂,g₂z⟩:=
    c30rTod5_the_two_weighted_native_coordinate_derivatives_of_one_original_smooth_angular_trial_are_actual_L2_linear_readers
       e es ν (fun _=>0) p₃ continuous_const p3'.continuous zeroK p3'.compact zeroS (p3'.within.trans χs)
  obtain ⟨B₁,B₁p,BB₁⟩:=r1'.bound
  obtain ⟨B₂,B₂p,BB₂⟩:=r2'.bound
  obtain ⟨M₁,m₁,md₁⟩:=c30rTod5_the_measured_native_localization_and_its_bounded_drift_coefficient_pay_the_actual_zeroth_order_L2_column
    μ ν back L lv r₁ r1'.continuous.measurable B₁ B₁p BB₁
  obtain ⟨M₂,m₂,md₂⟩:=c30rTod5_the_measured_native_localization_and_its_bounded_drift_coefficient_pay_the_actual_zeroth_order_L2_column
    μ ν back L lv r₂ r2'.continuous.measurable B₂ B₂p BB₂
  let K₁:E→ₗ[ℝ]Lp ℝ 2 ν:=M₁.comp A
  let K₂:E→ₗ[ℝ]Lp ℝ 2 ν:=M₂.comp A
  refine ⟨G₁,G₂,K₁,K₂,B₁*‖L‖,B₂*‖L‖,mul_nonneg B₁p (norm_nonneg _),
     mul_nonneg B₂p (norm_nonneg _),?_,?_,?_,?_,?_,?_⟩
  · intro u
    filter_upwards [g₁ u] with x H
    rw [H]
    change p₁ x*(du u x).1+p₂ x*(du u x).2=
      s x*(Real.sqrt (a x)*(du u x).1+(b x/Real.sqrt (a x))*(du u x).2)
    dsimp [p₁,p₂]
    ring
  · intro u
    filter_upwards [g₂ u] with x H
    rw [H]
    change 0*(du u x).1+p₃ x*(du u x).2=
      s x*(Real.sqrt (c x-(b x)^2/a x)*(du u x).2)
    dsimp [p₃]
    ring
  · intro u
    filter_upwards [m₁ (A u),qp.ae_eq_comp (av u),backRead] with x H u₀ bx
    change (M₁ (A u)) x=(P x (b' u x)).1
    rw [H,bx]
    change r₁ x*(A u) (e.symm x)=s x*(Real.sqrt (a x)*(u.val (e.symm x)*h x)+
      (b x/Real.sqrt (a x))*(u.val (e.symm x)*k x))
    have z:(A u) (back x)=u.val (back x):=u₀
    rw [bx] at z
    rw [z]
    dsimp [r₁]
    ring
  · intro u
    filter_upwards [m₂ (A u),qp.ae_eq_comp (av u),backRead] with x H u₀ bx
    change (M₂ (A u)) x=(P x (b' u x)).2
    rw [H,bx]
    change r₂ x*(A u) (e.symm x)=s x*(Real.sqrt (c x-(b x)^2/a x)*(u.val (e.symm x)*k x))
    have z:(A u) (back x)=u.val (back x):=u₀
    rw [bx] at z
    rw [z]
    dsimp [r₂]
    ring
  · intro u
    exact ⟨md₁ (A u),md₂ (A u)⟩
  · intro u one
    exact ⟨g₁z u one,g₂z u one⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_original_angular_chart_and_its_weighted_measured_reader_pay_two_exact_gradient_and_drift_L2_columns