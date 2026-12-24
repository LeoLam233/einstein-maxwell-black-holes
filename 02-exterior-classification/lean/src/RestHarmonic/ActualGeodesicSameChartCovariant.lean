import integration_tod3.RestActualGeodesicCoordinateGamma
import GEODESIC_ACTUAL_NORMAL_ENERGY
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Nonlinear physical chart changes preserve the actual affine
geodesic, including all velocity slots. The Hessian of the true
coordinate change is exactly the Christoffel inhomogeneous term. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function ChartCovariance Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

def restMassActualWrittenGeodesicPush (f : SpaceTimeModel→SpaceTimeModel)
    (c : ℝ→GeodesicState) (t : ℝ) : GeodesicState :=
  (f (c t).1,fderiv ℝ f (c t).1 (c t).2)

theorem rest_mass_actual_geodesic_field_same_open_written_germ
    (g G : Cov2) (x v : SpaceTimeModel) (H : G=ᶠ[𝓝 x] g) :
    geodesicField G (x,v)=geodesicField g (x,v) := by
  have C (i j k : Ix4) : christoffel G x i j k=christoffel g x i j k := by
    have Q (i j : Ix4) : (fun y=>G y i j)=ᶠ[𝓝 x](fun y=>g y i j) :=
      H.mono (fun y Y=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i j) Y)
    unfold christoffel chartPartial
    rw [H.eq_of_nhds]
    simp only [(Q _ _).fderiv_eq]
  apply Prod.ext
  · rfl
  · rw [chartGamma_geodesic,chartGamma_geodesic]
    congr 1
    apply PiLp.ext
    intro a
    simp only [chartGamma_coord,C]

theorem rest_mass_actual_same_affine_geodesic_covariant_under_true_chart
    (g G : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (U V : Set SpaceTimeModel) (I : Set ℝ)
    (Uo : IsOpen U) (eq : EqOn G (actualCoordinatePull f g) U)
    (mapF : MapsTo f U V)
    (diff : ∀ x∈U,ContDiffAt ℝ 2 f x)
    (hJ : ∀ x∈U,IsUnit (actualChartJacobian f x).det)
    (hG : ∀ y∈V,MetricConnectionAt g y)
    (hD : ∀ y∈V,IsUnit (g y).det) (hGd : ∀ y∈V,MetricJetAt g y)
    (c : ℝ→GeodesicState) (arc : TrueGeodesicArc G U c I) :
    TrueGeodesicArc g V (restMassActualWrittenGeodesicPush f c) I := by
  have A : TrueGeodesicArc (actualCoordinatePull f g) U c I := by
    intro t ht
    have S := arc t ht
    refine ⟨S.1,?_⟩
    have E := rest_mass_actual_geodesic_field_same_open_written_germ _ G (c t).1 (c t).2
      ((Uo.eventually_mem S.1).mono eq)
    exact E ▸ S.2
  intro t ht
  let x := (c t).1
  let v := (c t).2
  let y := f x
  let w := fderiv ℝ f x v
  have hx : x∈U := (A t ht).1
  have hy : y∈V := mapF hx
  have FC := diff x hx
  have u1 : HasDerivAt (fun r=>f (c r).1) w t :=
    (FC.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq t (A.position_jet ht) rfl
  have u2 := ((FC.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have val := u2.comp_hasDerivAt_of_eq t (A.position_jet ht) rfl
  have vv := A.velocity_jet ht
  have F : (geodesicField (actualCoordinatePull f g) (c t)).2=
        -chartGamma (actualCoordinatePull f g) x v v := chartGamma_geodesic _ x v
  rw [F] at vv
  have R := val.clm_apply vv
  have K := rest_mass_actual_coordinate_full_Christoffel_motion g f x FC (hJ x hx)
    (hG y hy) (hD y hy) (hGd y hy) v v
  have E : fderiv ℝ (fderiv ℝ f) x v v+
      fderiv ℝ f x (-chartGamma (actualCoordinatePull f g) x v v)= -chartGamma g y w w := by
    rw [map_neg,K]
    abel
  have R2 : HasDerivAt (fun r=>fderiv ℝ f (c r).1 (c r).2) (-chartGamma g y w w) t := by
    change HasDerivAt _ (fderiv ℝ (fderiv ℝ f) x v v+
      fderiv ℝ f x (-chartGamma (actualCoordinatePull f g) x v v)) t at R
    exact E ▸ R
  refine ⟨hy,?_⟩
  have U := u1.prodMk R2
  have U2 : geodesicField g (restMassActualWrittenGeodesicPush f c t)= (w,-chartGamma g y w w) := by
    change geodesicField g (y,w)=_
    apply Prod.ext
    · rfl
    · exact chartGamma_geodesic g y w
  rw [U2]
  exact U

#print axioms rest_mass_actual_geodesic_field_same_open_written_germ
#print axioms rest_mass_actual_same_affine_geodesic_covariant_under_true_chart
end
end EMClassification.Tod3.RestHarmonic
