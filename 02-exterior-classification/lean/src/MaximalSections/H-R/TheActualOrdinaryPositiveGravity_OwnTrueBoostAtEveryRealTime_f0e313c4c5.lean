import C30RTod5TheRealTwoAxisFlightReadsTheOldStationaryProductAsTheVerySameSignedRindlerTransitionOnAnOpenGerm
import C30RSeatEndsTheActualZeroTimeEventOfTheOrdinaryPositiveGravityClockUsesItsPreciseConstantRatioOnTheOriginalTwoGaussianAxesAndItsActualSpatialLabelR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S]
  [ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- Ordinary positive gravity does not use the same written zero
ratio as a double corner. Its two fixed positive multipliers and
its original signed stationary time must both survive the switch
to the physical two-axis writer. -/
theorem c30rTod5_the_ordinary_positive_terminal_uses_its_actual_two_fixed_normal_ratios_at_every_original_clock_value
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))
    (J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ:ℝ)(kp:0<κ)(σ l η:ℝ)
    (actual:∀r∈Ioo (0:ℝ) η,∀p:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r p)=J r (p.1+σ*t,P.eval (σ*t) p.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (i:C)(r:ℝ)(rp:0<r)(small:(κ/2)*r^2<η)(rd:l< -Real.log r)
    (t:ℝ)(y:C)(ys:P.eval (σ*t) y∈(chartAt Ω i).source):
    let μ:=Real.sqrt (κ/2)
    let s:=-Real.log r
    let a:=(r*μ)*Real.exp (κ*(σ*t))
    let b:=(r*μ⁻¹)*Real.exp (-(κ*(σ*t)))
    let z:=c30rTod5CanonicalTravelSlots.symm (a,b,(chartAt Ω i) (P.eval (σ*t) y))
    0<z 0 ∧ 0<z 1 ∧ (N.product (t,e.symm (s,y))).val=actualArmSpacetimeRead J κ i z :=by
  intro μ s a b z
  have μp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
  have ap:0<a:=mul_pos (mul_pos rp μp) (Real.exp_pos _)
  have bp:0<b:=mul_pos (mul_pos rp (inv_pos.mpr μp)) (Real.exp_pos _)
  have A₀:z 0=a:=rfl
  have B₀:z 1=b:=rfl
  have Θ:(z 2,z 3)=(chartAt Ω i) (P.eval (σ*t) y):=rfl
  have res:Real.exp (-s)=r:=by dsimp only [s];rw [neg_neg,Real.exp_log rp]
  have kr:0<κ/2*r^2:=mul_pos (half_pos kp) (sq_pos_of_pos rp)
  have zero:=event s rd y
  rw [res] at zero
  refine ⟨A₀.symm ▸ ap,B₀.symm ▸ bp,?_⟩
  change (N.product (t,e.symm (s,y))).val=
    J (κ*z 0*z 1/2) (Real.log (z 0)/κ,(chartAt Ω i).symm (z 2,z 3))
  rw [A₀,B₀,Θ,(chartAt Ω i).left_inv ys,N.flow,zero,actual _ ⟨kr,small⟩]
  have H₁:Real.exp (κ*(σ*t))*Real.exp (-(κ*(σ*t)))=1:=by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have radial:κ*a*b/2=(κ/2)*r^2:=by
    have hμ:μ*μ⁻¹=1:=mul_inv_cancel₀ μp.ne'
    calc
      _= (κ/2)*r^2*(μ*μ⁻¹)*(Real.exp (κ*(σ*t))*Real.exp (-(κ*(σ*t)))):=by dsimp only [a,b];ring
      _=_:=by rw [hμ,H₁,mul_one,mul_one]
  have vs:Real.log μ=Real.log (κ/2)/2:=Real.log_sqrt (half_pos kp).le
  have v:Real.log a/κ= -((2*s-Real.log (κ/2))/(2*κ))+σ*t:=by
    dsimp only [a,s]
    rw [Real.log_mul (mul_pos rp μp).ne' (Real.exp_pos _).ne',Real.log_mul rp.ne' μp.ne',Real.log_exp,vs]
    field_simp [kp.ne']
    ring
  rw [radial,v]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_ordinary_positive_terminal_uses_its_actual_two_fixed_normal_ratios_at_every_original_clock_value
