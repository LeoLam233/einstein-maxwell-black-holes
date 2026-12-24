import integration_tod3.RestActualKomarRestScaleTransport

/-! The rest-scale corrected Komar expression in the harmonic
written chart is exactly the pullback of the same original
physical form, multiplied by the positive time normalization. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_mass_actual_corrected_Komar_written_transport_positive_rest_scale
    (g B : Cov2) (a b : SpaceTimeModel→ℝ) (σ τ c : ℝ)
    (σ1 : σ=1 ∨ σ= -1) (τ1 : τ=1 ∨ τ= -1)
    (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (VO : IsOpen V) (OO : IsOpen Ω) (F : ContDiffOn ℝ ∞ f V) (map : MapsTo f V Ω)
    (G : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (time : ∀ y∈V,fderiv ℝ f y (eAxis 0)=c • eAxis 0)
    (x : SpaceTimeModel) (hx : x∈V) (det : (g (f x)).det<0)
    (sign : 0<σ*τ*(actualChartJacobian f x).det) :
    restActualWrittenCorrectedKomarIm (actualCoordinatePull f g) (actualCoordinatePull f B)
      (fun y=>c*a (f y)) (fun y=>c*b (f y)) τ x=
      c • actualCoordinatePull f (restActualWrittenCorrectedKomarIm g B a b σ) x := by
  let g' := actualCoordinatePull f g
  let B' := actualCoordinatePull f B
  let K := restWrittenTimeExterior g
  let u := restWrittenSignedDual σ g K
  let v := restWrittenSignedDual σ g B
  have kg : restWrittenTimeExterior g' x=c • actualCoordinatePull f K x :=
    rest_mass_actual_time_Killing_two_true_rest_scale g f V Ω VO OO F map G c time x hx
  have H (H₁ : Cov2) :
      restWrittenSignedDual τ g' (actualCoordinatePull f H₁) x=
        actualCoordinatePull f (restWrittenSignedDual σ g H₁) x :=
    rest_mass_actual_signed_hodge_chart_covariance g H₁ f x σ τ σ1 τ1 det sign
  have Ku : restWrittenSignedDual τ g' (restWrittenTimeExterior g') x=c • actualCoordinatePull f u x := by
    have E := actual_hodge_point_congr g' (restWrittenTimeExterior g') (fun y=>c • actualCoordinatePull f K y) x kg
    have D : restWrittenSignedDual τ g' (restWrittenTimeExterior g') x=
        restWrittenSignedDual τ g' (fun y=>c • actualCoordinatePull f K y) x := by
      ext i j
      exact congrArg (fun Z : Matrix Ix4 Ix4 ℝ=>τ*Z i j) E
    rw [D,rest_mass_actual_signed_hodge_source_constant,H]
  have Bv : restWrittenSignedDual τ g' B' x=actualCoordinatePull f v x := H B
  have E : restActualWrittenCorrectedKomarIm g B a b σ=
      correctedByTwo u (scalarCov2 a v) (scalarCov2 (fun y=> -b y) B) := by
    funext z
    ext i j
    simp only [restActualWrittenCorrectedKomarIm,correctedByTwo,scalarCov2,Matrix.of_apply,u,v,K]
    ring
  ext i j
  change restActualWrittenCorrectedKomarIm g' B' (fun y=>c*a (f y)) (fun y=>c*b (f y)) τ x i j=_
  rw [E,Matrix.smul_apply,smul_eq_mul,actual_coordinatePull_corrected u v B a (fun y=> -b y) f x i j]
  simp only [restActualWrittenCorrectedKomarIm,Matrix.of_apply,Ku,Bv,Matrix.smul_apply,smul_eq_mul]
  change c*actualCoordinatePull f u x i j-
    2*(c*a (f x)*actualCoordinatePull f v x i j-c*b (f x)*B' x i j)=
    c*(actualCoordinatePull f u x i j-
      2*(a (f x)*actualCoordinatePull f v x i j+(-b (f x))*B' x i j))
  ring

#print axioms rest_mass_actual_corrected_Komar_written_transport_positive_rest_scale
end
end EMClassification.Tod3.RestHarmonic
