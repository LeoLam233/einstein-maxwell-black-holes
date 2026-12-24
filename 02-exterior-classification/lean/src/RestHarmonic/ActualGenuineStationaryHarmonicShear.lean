import integration_tod3.RestActualStationaryChartBook
import integration_tod3.StationaryActualCoordinateExterior

/-! A written inverse shear preserving the true stationary
time vector preserves all metric time jets and the electric/
magnetic contractions of the identical physical two-form. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 ChartCovariance StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualKeepsStationaryTime (f : SpaceTimeModel→SpaceTimeModel) (V : Set SpaceTimeModel) : Prop :=
  ∀ x∈V,∀ a,actualChartJacobian f x a 0=(if a=0 then 1 else 0)

theorem rest_actual_time_preserving_inverse_has_zero_Jacobian_time_jet
    (f : SpaceTimeModel→SpaceTimeModel) (V : Set SpaceTimeModel) (O : IsOpen V)
    (F : ContDiffOn ℝ ∞ f V) (time : restActualKeepsStationaryTime f V)
    (x : SpaceTimeModel) (hx : x∈V) :
    matrixChartPartial (actualChartJacobian f) x 0=0 := by
  ext a b
  have C : ContDiffAt ℝ 2 (fun y=>f y a) x :=
    (((axisRead a).contDiff.comp_contDiffOn F) x hx).contDiffAt (O.mem_nhds hx) |>.of_le (by simp)
  have E : (fun y=>actualChartJacobian f y a 0)=ᶠ[𝓝 x](fun _=>(if a=0 then 1 else 0 : ℝ)) :=
    (O.eventually_mem hx).mono (fun y hy=>time y hy a)
  change chartPartial (fun y=>chartPartial (fun z=>f z a) y b) x 0=0
  rw [actual_scalarChartPartial_second_symm (fun y=>f y a) x C 0 b]
  change (fderiv ℝ (fun y=>actualChartJacobian f y a 0) x) (eAxis b)=0
  rw [E.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (if a=0 then 1 else 0 : ℝ) x).fderiv]
  rfl

theorem rest_actual_written_stationarity_transfers_to_true_harmonic_shear
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (O : IsOpen V) (OΩ : IsOpen Ω) (F : ContDiffOn ℝ ∞ f V) (map : MapsTo f V Ω)
    (S : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω)
    (time : restActualKeepsStationaryTime f V)
    (gTime : ∀ y∈Ω,∀ i j,restWrittenMetricFirst g y 0 i j=0)
    (x : SpaceTimeModel) (hx : x∈V) (a b : Ix4) :
    restWrittenMetricFirst (actualCoordinatePull f g) x 0 a b=0 := by
  have gd (a b : Ix4) : DifferentiableAt ℝ (fun y=>g y a b) (f x) :=
    ((S a b _ (map hx)).contDiffAt (OΩ.mem_nhds (map hx))).differentiableAt (by simp)
  have F₂ : ContDiffAt ℝ 2 f x := ((F x hx).contDiffAt (O.mem_nhds hx)).of_le (by simp)
  have E := actual_matrixChartPartial_coordinatePull g f x 0 F₂ gd
  have JT := rest_actual_time_preserving_inverse_has_zero_Jacobian_time_jet f V O F time x hx
  have H : matrixChartPartial g (f x) 0=0 := by
    ext a b
    exact gTime (f x) (map hx) a b
  have J : (∑ d : Ix4,actualChartJacobian f x d 0 • matrixChartPartial g (f x) d)=0 := by
    rw [Finset.sum_eq_single 0]
    · rw [H,smul_zero]
    · intro i _ hi
      rw [time x hx i,ite_eq_right hi,zero_smul]
    · simp
  dsimp only at E
  simp only [JT,J,Matrix.transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero] at E
  exact congrArg (fun A : Mat=>A a b) E

theorem rest_actual_time_preserving_twoform_exact_contraction
    (B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (J0 : ∀ a,actualChartJacobian f x a 0=(if a=0 then 1 else 0)) (i : Ix4) :
    actualCoordinatePull f B x 0 i=∑ j : Ix4,actualChartJacobian f x j i*B (f x) 0 j := by
  let J := actualChartJacobian f x
  have H (j : Ix4) : (J.transpose*B (f x)) 0 j=B (f x) 0 j := by
    rw [Matrix.mul_apply,Finset.sum_eq_single 0]
    · change J 0 0*B (f x) 0 j=B (f x) 0 j
      have q0 : J 0 0=1 := (J0 0).trans (ite_eq_left rfl)
      rw [q0,one_mul]
    · intro k _ hk
      change J k 0*B (f x) k j=0
      have q0 : J k 0=0 := (J0 k).trans (ite_eq_right hk)
      rw [q0,zero_mul]
    · simp
  change (J.transpose*B (f x)*J) 0 i=_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun j _=>by rw [H,mul_comm])

theorem rest_actual_signed_Hodge_transfers_same_orientation
    (g B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (σ : ℝ)
    (neg : (g (f x)).det<0) (J0 : 0<(actualChartJacobian f x).det) :
    restWrittenSignedDual σ (actualCoordinatePull f g) (actualCoordinatePull f B) x=
      actualCoordinatePull f (restWrittenSignedDual σ g B) x := by
  ext i j
  change σ*hodgeTwo (actualCoordinatePull f g) (actualCoordinatePull f B) x i j=
      actualCoordinatePull f (restWrittenSignedDual σ g B) x i j
  rw [actual_coordinate_hodge_pull_pos g B f x neg J0 i j]
  change σ*((actualChartJacobian f x).transpose*hodgeTwo g B (f x)*actualChartJacobian f x) i j=
    ((actualChartJacobian f x).transpose*(σ • hodgeTwo g B (f x))*actualChartJacobian f x) i j
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]

theorem rest_actual_potential_pull_preserves_same_time_contraction
    (B : Cov2) (u : SpaceTimeModel→ℝ) (f : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) (df : DifferentiableAt ℝ f x) (du : DifferentiableAt ℝ u (f x))
    (J0 : ∀ a,actualChartJacobian f x a 0=(if a=0 then 1 else 0))
    (read : ∀ a,chartPartial u (f x) a=B (f x) 0 a) (i : Ix4) :
    chartPartial (u ∘ f) x i=actualCoordinatePull f B x 0 i := by
  change chartPartial (fun y=>u (f y)) x i=actualCoordinatePull f B x 0 i
  rw [actual_scalarChartPartial_comp f u x i df du,
      rest_actual_time_preserving_twoform_exact_contraction B f x J0 i]
  simp only [read]

#print axioms rest_actual_written_stationarity_transfers_to_true_harmonic_shear
#print axioms rest_actual_time_preserving_twoform_exact_contraction
#print axioms rest_actual_signed_Hodge_transfers_same_orientation
#print axioms rest_actual_potential_pull_preserves_same_time_contraction
end
end EMClassification.Tod3.RestHarmonic
