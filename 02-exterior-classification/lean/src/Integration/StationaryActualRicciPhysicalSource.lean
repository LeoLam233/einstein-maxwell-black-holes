import integration_tod3.StationaryActualAngularRicci
import integration_tod3.StationaryActualAngleResidualJoin
import integration_tod3.StationaryActualSignedSource

/-! The actual Ricci-angle theorem consumed by the actual
two-field Einstein residual in the same chart. K is the genuine
complex Killing form and the second Maxwell slot is the one
whose real part is exactly dζ/2. -/
namespace EMClassification.Tod3.StationaryTransform
open Tod4 StationaryRicci
open scoped Topology BigOperators
noncomputable section

def actualWrittenRicciMatrix (g : Cov2) (x : SpaceTimeModel) : R4 :=
  Matrix.of (fun i j=>ricci g x i j)

def trueWrittenAngleResidual (g : ℝ→Cov2) (P Q : ℝ→Two) (x : SpaceTimeModel) (t : ℝ) : R4 :=
  actualWrittenRicciMatrix (g t) x-actualTwoFieldSource (g t x)⁻¹ (P t) (Q t)

theorem actual_stationaryKillingExterior_twiceGrad
    (g : Cov2) (x : SpaceTimeModel) (H : MetricConnectionAt g x)
    (hK : ∀ i j,writtenStationaryGradY g x i j= -writtenStationaryGradY g x j i) (i j : Ix) :
    writtenZetaExterior (writtenStationaryY g) x i j=2*writtenStationaryGradY g x i j := by
  rw [actual_writtenZetaExterior_is_covariant g (writtenStationaryY g) x H]
  change writtenStationaryGradY g x i j-writtenStationaryGradY g x j i=_
  rw [hK j i]
  ring

theorem actual_angular_Ricci_fit_second_physical_source
    (g : ℝ→Cov2) (θ : ℝ) (x : SpaceTimeModel) (ζ : SpaceTimeModel→Cov)
    (H : MetricConnectionAt (g θ) x)
    (hK : ∀ i j,writtenStationaryGradY (g θ) x i j= -writtenStationaryGradY (g θ) x j i)
    (K P₂ : Two) (J : R4) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g θ x=J.transpose*ηLorentzFour*J) (hg : IsUnit (g θ x).det)
    (hKs : skew K) (hP₂s : skew P₂)
    (hKd : physicalPointDual (g θ x) (complexReMatrix K) s=complexImMatrix K)
    (hP₂d : physicalPointDual (g θ x) (complexReMatrix P₂) s=complexImMatrix P₂)
    (readK : ∀ i j,(K i j).re=writtenZetaExterior (writtenStationaryY (g θ)) x i j)
    (readB : ∀ i j,writtenZetaExterior ζ x i j=2*(P₂ i j).re)
    (hR : ∀ b c,HasDerivAt (fun t=>ricci (g t) x b c)
      (rankOneRicciSlot (fun j=>ricci (g θ) x j 0) (ζ x) b c+
        actualAngularRicciResidual (g θ) ζ x b c) θ) :
    MatrixAngleDeriv (fun t=>actualWrittenRicciMatrix (g t) x)
      (rankSymmetricReply (ζ x) (actualWrittenRicciMatrix (g θ) x)-
        sourcePairMatrix (g θ x)⁻¹ K P₂) θ := by
  intro b c
  have eq : actualAngularRicciResidual (g θ) ζ x b c=
      -sourcePair (fun i j=>((g θ x)⁻¹ : R4) i j) K P₂ b c := by
    exact actual_signed_dual_angular_Ricci (g θ x) J s hs hJ hMet hg K P₂
      (writtenMatrix (writtenZetaExterior ζ) x) (fun i j=>2*writtenStationaryGradY (g θ) x i j)
      b c hKs hP₂s hKd hP₂d
      (fun i j=>(readK i j).trans (actual_stationaryKillingExterior_twiceGrad (g θ) x H hK i j))
      readB
  have h := hR b c
  rw [eq] at h
  simp only [actualWrittenRicciMatrix,Matrix.of_apply,rankSymmetricReply,Matrix.sub_apply,
    actual_sourcePairMatrix_read,rankOneRicciSlot] at h ⊢
  exact h

theorem actual_same_chart_Ricci_Maxwell_residual
    (g : ℝ→Cov2) (θ : ℝ) (x : SpaceTimeModel) (P Q : ℝ→Two) (K : Two)
    (ζ : SpaceTimeModel→Cov) (hg : (g θ x).transpose=g θ x)
    (hRic : MatrixAngleDeriv (fun t=>actualWrittenRicciMatrix (g t) x)
      (rankSymmetricReply (ζ x) (actualWrittenRicciMatrix (g θ) x)-
        sourcePairMatrix (g θ x)⁻¹ K (Q θ)) θ)
    (hStress : let S : ℝ→R4 := fun t=>actualTwoFieldSource (g t x)⁻¹ (P t) (Q t)
      let M := rankTerm stationTime (ζ x)
      MatrixAngleDeriv S (M.transpose*S θ+S θ*M-sourcePairMatrix (g θ x)⁻¹ K (Q θ)) θ) :
    MatrixAngleDeriv (trueWrittenAngleResidual g P Q x)
      (rankSymmetricReply (ζ x) (trueWrittenAngleResidual g P Q x θ)) θ := by
  let S : ℝ→R4 := fun t=>actualTwoFieldSource (g t x)⁻¹ (P t) (Q t)
  let Ric : ℝ→R4 := fun t=>actualWrittenRicciMatrix (g t) x
  let E : R4 := -(sourcePairMatrix (g θ x)⁻¹ K (Q θ))
  have hs : (((g θ x)⁻¹ : R4)).transpose=(g θ x)⁻¹ := by rw [Matrix.transpose_nonsing_inv,hg]
  have hSs := actual_two_field_source_symmetric (g θ x)⁻¹ (P θ) (Q θ) hs
  refine actual_join_Ricci_and_Maxwell_residual Ric S (ζ x) E θ hSs ?_ ?_
  · simpa only [E,sub_eq_add_neg] using hRic
  · simpa only [E,sub_eq_add_neg] using hStress

#print axioms actual_stationaryKillingExterior_twiceGrad
#print axioms actual_angular_Ricci_fit_second_physical_source
#print axioms actual_same_chart_Ricci_Maxwell_residual
end
end EMClassification.Tod3.StationaryTransform

