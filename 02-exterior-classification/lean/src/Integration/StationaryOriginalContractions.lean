import integration_tod3.StationaryThetaActual
import integration_tod3.StationaryRankPullback

/-! A direct use of the original L and C contractions in the
physical auxiliary-field closure. The apparent quotient gradient
hypothesis is derived on the same chart from V=χ Φ'. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped BigOperators ContDiff Topology
noncomputable section

theorem actual_contraction_Z_for_chart_quotient
    (χ V Φ : SpaceTimeModel→ℂ) (C L : SpaceTimeModel→Two) (T : One) (x : SpaceTimeModel)
    (hdχ : DifferentiableAt ℝ χ x) (hdΦ : DifferentiableAt ℝ Φ x)
    (hEq : V =ᶠ[𝓝 x] (fun y=>χ y*Φ y))
    (hC : iTwo T (C x)=chartPotentialOne χ x)
    (hL : iTwo T (L x)=chartPotentialOne V x) (i : Ix) :
    iTwo T (subtractComplexField (L x) (C x) (Φ x)) i=χ x*chartPotentialOne Φ x i := by
  have hi : iTwo T (subtractComplexField (L x) (C x) (Φ x)) i=
      iTwo T (L x) i-Φ x*iTwo T (C x) i := by
    unfold iTwo subtractComplexField
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [hi,hC,hL]
  unfold chartPotentialOne
  have hv : dSlot V x i=dSlot (fun y=>χ y*Φ y) x i := by
    unfold dSlot
    rw [hEq.fderiv_eq]
  rw [hv,dSlot_mul i hdχ hdΦ]
  ring

theorem actual_auxiliary_from_original_contractions
    (χ χbar V Φ : SpaceTimeModel→ℂ) (w T : SpaceTimeModel→One)
    (L C Cbar : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (Ld : ∀ i j,DifferentiableAt ℝ (fun y=>L y i j) x)
    (Cd : ∀ i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (χd : DifferentiableAt ℝ χ x) (χbd : DifferentiableAt ℝ χbar x)
    (Φd : ContDiffAt ℝ 2 Φ x) (Veq : V =ᶠ[𝓝 x] (fun y=>χ y*Φ y))
    (wd : ∀ i,DifferentiableAt ℝ (fun y=>w y i) x)
    (Ls : skew (L x)) (Cs : skew (C x)) (bs : skew (Cbar x))
    (Lc : dTwo (dChartTwo L x)=0) (Cc : dTwo (dChartTwo C x)=0)
    (primitive : dOne (dChartOne w x)=thetaForm χ χbar C Cbar x)
    (ct : iTwo (T x) (C x)=chartPotentialOne χ x)
    (bt : iTwo (T x) (Cbar x)=chartPotentialOne χbar x)
    (lt : iTwo (T x) (L x)=chartPotentialOne V x)
    (orthog : wedge22 (Cbar x) (subtractComplexField (L x) (C x) (Φ x))=0) :
    dTwo (dChartTwo (fun y=>newField (χbar y)
      (subtractComplexField (L y) (C y) (Φ y)) (w y) (chartPotentialOne Φ y)) x)=0 := by
  have Zs : skew (subtractComplexField (L x) (C x) (Φ x)) := by
    intro i j
    unfold subtractComplexField
    rw [Ls i j,Cs i j]
    ring
  have hzp := actual_contraction_Z_for_chart_quotient χ V Φ C L (T x) x χd
    (Φd.differentiableAt (by decide)) Veq ct lt
  exact actual_auxiliary_closed_on_chart χ χbar Φ w T L C Cbar x Ld Cd χbd Φd wd
    Zs bs Lc Cc (fun i j=>congrArg (fun field : Two=>field i j) primitive) bt hzp orthog

theorem actual_auxiliary_normalized_potential
    (χ χbar V Φ : SpaceTimeModel→ℂ) (w T : SpaceTimeModel→One)
    (L C : SpaceTimeModel→Two) (x : SpaceTimeModel) (D : ℂ)
    (χ0 : χ x≠0) (hdχ : DifferentiableAt ℝ χ x) (hdΦ : DifferentiableAt ℝ Φ x)
    (hEq : V =ᶠ[𝓝 x] (fun y=>χ y*Φ y))
    (Ls : skew (L x)) (Cs : skew (C x))
    (hC : iTwo (T x) (C x)=chartPotentialOne χ x)
    (hL : iTwo (T x) (L x)=chartPotentialOne V x)
    (Dread : D=χbar x*χ x) (wt : (∑ a,T x a*w x a)=1-D) :
    iTwo (T x) (newField (χbar x) (subtractComplexField (L x) (C x) (Φ x))
       (w x) (chartPotentialOne Φ x))=chartPotentialOne Φ x := by
  have Zs : skew (subtractComplexField (L x) (C x) (Φ x)) := by
    intro i j
    unfold subtractComplexField
    rw [Ls i j,Cs i j]
    ring
  exact actual_newField_potential _ _ D _ _ _ _ χ0 Dread Zs wt
    (actual_contraction_Z_for_chart_quotient χ V Φ C L (T x) x hdχ hdΦ hEq hC hL)

#print axioms actual_contraction_Z_for_chart_quotient
#print axioms actual_auxiliary_from_original_contractions
#print axioms actual_auxiliary_normalized_potential
end
end EMClassification.Tod3.StationaryTransform

