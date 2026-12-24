import integration_tod3.StationaryOriginalContractions
import integration_tod3.StationaryMetricAngle

/-! C30R L3082–3088. Actual spatial jet of the angular generator.
The same rank pullback turns Ω=2D Re(dot G) into dζ when its
Killing contraction is D dσ. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped Topology BigOperators
noncomputable section

def zetaChart (σ : SpaceTimeModel→ℂ) (w wdot : SpaceTimeModel→One) (x : SpaceTimeModel) : One :=
  fun i=>wdot x i-σ x*w x i

theorem actual_zeta_exterior
    (σ : SpaceTimeModel→ℂ) (w wdot : SpaceTimeModel→One) (x : SpaceTimeModel)
    (hσ : DifferentiableAt ℝ σ x)
    (hw : ∀ i,DifferentiableAt ℝ (fun y=>w y i) x)
    (hwdot : ∀ i,DifferentiableAt ℝ (fun y=>wdot y i) x)
    (i j : Ix) :
    dOne (dChartOne (zetaChart σ w wdot) x) i j=
      dOne (dChartOne wdot x) i j-σ x*dOne (dChartOne w x) i j+
        wedge11 (w x) (chartPotentialOne σ x) i j := by
  have h (i j : Ix) :
      dChartOne (zetaChart σ w wdot) x i j =
        dSlot (fun y=>wdot y j) x i-(dSlot σ x i*w x j+σ x*dSlot (fun y=>w y j) x i) := by
    change dSlot (fun y=>wdot y j-σ y*w y j) x i = _
    rw [dSlot_sub i (f:=fun y=>wdot y j) (g:=fun y=>σ y*w y j) (hwdot j) (hσ.mul (hw j)),
      dSlot_mul i hσ (hw j)]
  unfold dOne
  rw [h,h]
  unfold dChartOne wedge11 chartPotentialOne
  ring

theorem actual_zeta_pull_of_real_angular_source
    (σ : SpaceTimeModel→ℂ) (w wdot : SpaceTimeModel→One) (T : One)
    (x : SpaceTimeModel) (D : ℂ) (Ω : Two) (D0 : D≠0) (Ωs : skew Ω)
    (hσ : DifferentiableAt ℝ σ x)
    (hw : ∀ i,DifferentiableAt ℝ (fun y=>w y i) x)
    (hwdot : ∀ i,DifferentiableAt ℝ (fun y=>wdot y i) x)
    (Ωread : ∀ i j,Ω i j=dOne (dChartOne wdot x) i j-σ x*dOne (dChartOne w x) i j)
    (ΩT : ∀ i,iTwo T Ω i=D*chartPotentialOne σ x i) (i j : Ix) :
    dOne (dChartOne (zetaChart σ w wdot) x) i j=pullActualTwo (rankAxis T (w x) D) Ω i j := by
  rw [actual_zeta_exterior σ w wdot x hσ hw hwdot,
    actual_rank_pull_two_expand (w x) T D Ω Ωs,ΩT j,ΩT i,Ωread i j]
  unfold wedge11
  field_simp
  ring

theorem actual_zeta_exterior_contract
    (ζ : SpaceTimeModel→One) (σ : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (T : One)
    (hζ : ∀ i,DifferentiableAt ℝ (fun y=>ζ y i) x)
    (hstat : ∀ i, (∑ a,T a*dChartOne ζ x a i)=0)
    (hread : (fun y=>∑ a,T a*ζ y a) =ᶠ[𝓝 x] (fun y=> -σ y))
    (hσ : DifferentiableAt ℝ σ x) :
    iTwo T (dOne (dChartOne ζ x))=chartPotentialOne σ x := by
  funext i
  have hconst (a : Ix) : HasFDerivAt (fun _ : SpaceTimeModel=>T a) 0 x :=
    hasFDerivAt_const (𝕜:=ℝ) _ _
  have hprod (a : Ix) : HasFDerivAt (fun y=>T a*ζ y a)
      (T a • fderiv ℝ (fun y=>ζ y a) x) x := by
    have h := (hconst a).mul (hζ a).hasFDerivAt
    convert h using 1
    ext v
    simp
  have hsum := HasFDerivAt.fun_sum (fun a (_ : a∈Finset.univ)=>hprod a)
  have hv := congrArg (fun F : SpaceTimeModel→L[ℝ] ℂ=>F (eAxis i)) hsum.fderiv
  have Hneg : HasFDerivAt (fun y=> -σ y) (-(fderiv ℝ σ x)) x := hσ.hasFDerivAt.neg
  rw [hread.fderiv_eq,Hneg.fderiv] at hv
  have Q : (∑ a,T a*dChartOne ζ x i a)= -dSlot σ x i := by
    simpa only [dChartOne,dSlot,neg_apply,sum_apply,
      smul_apply,smul_eq_mul] using hv.symm
  unfold iTwo dOne chartPotentialOne
  simp only [mul_sub,Finset.sum_sub_distrib,hstat i,Q,zero_sub,neg_neg]

#print axioms actual_zeta_exterior
#print axioms actual_zeta_pull_of_real_angular_source
#print axioms actual_zeta_exterior_contract
end
end EMClassification.Tod3.StationaryTransform

