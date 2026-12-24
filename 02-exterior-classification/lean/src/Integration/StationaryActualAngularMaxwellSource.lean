import integration_tod3.StationaryShiftedKillingTrueExterior
import integration_tod3.StationaryActualConnectionShapeJets
import integration_tod3.StationaryMixedActualJet

/-! The actual angular generator and the actual second physical
Maxwell field. Differentiation of dw is through the true mixed
chart-angle derivative; physical co-closure transfers over the
neighbourhood equality B=2 Re ℱ₂′, not only point equality. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped Topology BigOperators ContDiff
noncomputable section

def angleOneFormDot (w : ℝ→SpaceTimeModel→V4) (θ : ℝ) (x : SpaceTimeModel) : V4 :=
  fun i=>StationaryRicci.angleTimeSlot (fun z=>w z.1 z.2 i) θ x

theorem actual_angle_exterior_diff (w : ℝ→SpaceTimeModel→V4) (θ : ℝ)
    (x : SpaceTimeModel) (i j : Ix)
    (hw : ∀ i,ContDiffAt ℝ 2 (fun p : ℝ×SpaceTimeModel=>w p.1 p.2 i) (θ,x)) :
    HasDerivAt (fun t=>realExteriorChart (w t) x i j)
      (realExteriorChart (angleOneFormDot w θ) x i j) θ := by
  exact (StationaryRicci.actual_mixed_chart_angle_derivative
    (fun p : ℝ×SpaceTimeModel=>w p.1 p.2 j) θ x i (hw j)).sub
      (StationaryRicci.actual_mixed_chart_angle_derivative
        (fun p : ℝ×SpaceTimeModel=>w p.1 p.2 i) θ x j (hw i))

theorem actual_angle_exterior_source_before_pull
    (w : ℝ→SpaceTimeModel→V4) (D : ℝ→ℝ) (G : ℝ→Two) (θ Ddot : ℝ)
    (x : SpaceTimeModel) (i j : Ix) (Gdot : ℂ)
    (hw : ∀ i,ContDiffAt ℝ 2 (fun p : ℝ×SpaceTimeModel=>w p.1 p.2 i) (θ,x))
    (hD0 : D θ≠0) (hD : HasDerivAt D Ddot θ)
    (hG : HasDerivAt (fun t=>G t i j) Gdot θ)
    (read : ∀ᶠ t in 𝓝 θ,realExteriorChart (w t) x i j=2*D t*(G t i j).re) :
    realExteriorChart (angleOneFormDot w θ) x i j-
      (Ddot/D θ)*realExteriorChart (w θ) x i j=2*D θ*Gdot.re :=
  actual_angular_theta_source D (fun t=>realExteriorChart (w t) x i j) (fun t=>G t i j)
    θ Ddot (realExteriorChart (angleOneFormDot w θ) x i j) Gdot hD0 hD
    (actual_angle_exterior_diff w θ x i j hw) hG read

theorem actual_coclosed_angular_source_from_second_field
    (g B : Cov2) (P₂ : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (hB : ∀ᶠ u in 𝓝 x,∀ i j,B u i j=2*(P₂ u i j).re)
    (hDual : ∀ᶠ u in 𝓝 x,hodgeTwo g (readRealTwo P₂) u=readImagTwo P₂ u)
    (hP : ∀ i j,DifferentiableAt ℝ (fun y=>P₂ y i j) x)
    (hClose : dTwo (dChartTwo P₂ x)=0) :
    ∀ i j k,exteriorDerivative (hodgeTwo g B) x i j k=0 := by
  have him := (actual_complex_closed_gives_real_pair P₂ x hP hClose).2
  have Eq (i j : Ix) : (fun u=>hodgeTwo g B u i j)=ᶠ[𝓝 x] (fun u=>2*readImagTwo P₂ u i j) := by
    filter_upwards [hB,hDual] with u hb hd
    have he (a b : Ix) : B u a b=2*readRealTwo P₂ u a b+0*readRealTwo P₂ u a b := by
      simpa only [readRealTwo,zero_mul,add_zero] using hb a b
    rw [actual_Hodge_point_linearity g (readRealTwo P₂) (readRealTwo P₂) u B 2 0 he i j,hd,zero_mul,add_zero]
  have R (d i j : Ix) :
      chartPartial (fun u=>hodgeTwo g B u i j) x d=2*chartPartial (fun u=>readImagTwo P₂ u i j) x d := by
    have r0 : chartPartial (fun u=>hodgeTwo g B u i j) x d=
        chartPartial (fun u=>2*readImagTwo P₂ u i j) x d := by
      unfold chartPartial
      rw [(Eq i j).fderiv_eq]
    exact r0.trans (StationaryRicci.actual_partial_const_mul 2 _ x d
      (Complex.imCLM.differentiableAt.comp x (hP i j)))
  intro i j k
  unfold exteriorDerivative
  simp only [R]
  have H := him i j k
  unfold exteriorDerivative at H
  linear_combination 2*H

#print axioms actual_angle_exterior_diff
#print axioms actual_angle_exterior_source_before_pull
#print axioms actual_coclosed_angular_source_from_second_field
end
end EMClassification.Tod3.StationaryTransform

