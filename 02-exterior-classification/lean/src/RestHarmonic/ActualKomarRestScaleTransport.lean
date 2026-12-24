import integration_tod3.RestActualKomarWrittenTransport
import integration_tod3.RestActualSameKomarConstantRestScale

/-! The genuine positive rest-time normalization multiplies the
one physical Komar two-form by the same constant. Both original
Maxwell primitives (fixed at the same actual asymptotic zero)
scale by that same factor; the actual Hodge orientation may be
written with either sign in the two different charts. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rest_mass_actual_time_Killing_two_true_rest_scale
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (O : IsOpen V) (OΩ : IsOpen Ω) (F : ContDiffOn ℝ ∞ f V) (map : MapsTo f V Ω)
    (G : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω) (c : ℝ)
    (time : ∀ y∈V,fderiv ℝ f y (eAxis 0)=c • eAxis 0)
    (x : SpaceTimeModel) (hx : x∈V) :
    restWrittenTimeExterior (actualCoordinatePull f g) x=
      c • actualCoordinatePull f (restWrittenTimeExterior g) x := by
  let a : WrittenCovector := fun y=>chartB g y (eAxis 0)
  let ac : WrittenCovector := fun y=>c • a y
  have f2 := ((F x hx).contDiffAt (O.mem_nhds hx)).of_le (show (2:WithTop ENat)≤∞ by simp)
  have gC : ContDiffOn ℝ ∞ (chartB g) Ω := actual_chartMetricCLM_smooth g Ω G
  have aD : DifferentiableAt ℝ a (f x) :=
    ((gC (f x) (map hx)).contDiffAt (OΩ.mem_nhds (map hx))).differentiableAt (by simp)
      |>.clm_apply (differentiableAt_const _)
  have acD : DifferentiableAt ℝ ac (f x) := by
    have d : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>c) (f x) := differentiableAt_const c
    exact d.smul aD
  have E (i : Ix4) :
      (fun y=>writtenStationaryY (actualCoordinatePull f g) y i)=ᶠ[𝓝 x]
        (fun y=>sectionPullOne f ac y (eAxis i)) := by
    filter_upwards [O.mem_nhds hx] with y hy
    have d := ((F y hy).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
    have T := actual_coordinatePull_chartB f g y d 0 i
    change (actualCoordinatePull f g y 0 i)=_
    rw [T,time y hy,map_smul]
    rfl
  have acRead (i : Ix4) : (fun y=>ac y (eAxis i))=(fun y=>c*writtenStationaryY g y i) := by
    funext y
    change c*chartB g y (eAxis 0) (eAxis i)=_
    rw [chartB_axes]
    rfl
  have scaled : writtenZetaExterior (fun y l=>ac y (eAxis l)) (f x)=c • restWrittenTimeExterior g (f x) := by
    ext i j
    have h (k : Ix4) : DifferentiableAt ℝ (fun y=>writtenStationaryY g y k) (f x) :=
      (((G 0 k) (f x) (map hx)).contDiffAt (OΩ.mem_nhds (map hx))).differentiableAt (by simp)
    have D (k l : Ix4) : chartPartial (fun y=>ac y (eAxis k)) (f x) l=
        c*chartPartial (fun y=>writtenStationaryY g y k) (f x) l := by
      unfold chartPartial
      rw [acRead,(h k).hasFDerivAt.const_mul c |>.fderiv,_root_.smul_apply,smul_eq_mul]
    change chartPartial (fun y=>ac y (eAxis j)) (f x) i-
      chartPartial (fun y=>ac y (eAxis i)) (f x) j=_
    rw [D,D]
    change c*chartPartial (fun y=>writtenStationaryY g y j) (f x) i-
      c*chartPartial (fun y=>writtenStationaryY g y i) (f x) j=
      c*(chartPartial (fun y=>writtenStationaryY g y j) (f x) i-
        chartPartial (fun y=>writtenStationaryY g y i) (f x) j)
    ring
  ext i j
  have H' (i j : Ix4) :
      chartPartial (fun y=>writtenStationaryY (actualCoordinatePull f g) y j) x i=
        chartPartial (fun y=>sectionPullOne f ac y (eAxis j)) x i := by
    unfold chartPartial
    rw [(E j).fderiv_eq]
  change chartPartial (fun y=>writtenStationaryY (actualCoordinatePull f g) y j) x i-
    chartPartial (fun y=>writtenStationaryY (actualCoordinatePull f g) y i) x j=_
  rw [H',H']
  have D := actual_exterior_covector_chart_pull ac f x f2 acD i j
  change chartPartial (fun y=>sectionPullOne f ac y (eAxis j)) x i-
    chartPartial (fun y=>sectionPullOne f ac y (eAxis i)) x j=_ at D
  rw [D]
  unfold actualCoordinatePull
  rw [scaled,Matrix.mul_smul,Matrix.smul_mul]

theorem rest_mass_actual_signed_hodge_source_constant
    (g F : Cov2) (σ c : ℝ) (x : SpaceTimeModel) :
    restWrittenSignedDual σ g (fun y=>c • F y) x=c • restWrittenSignedDual σ g F x := by
  have Q (a b : Ix4) : raiseTwo g (fun y=>c • F y) x a b=c*raiseTwo g F x a b := by
    unfold raiseTwo
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))
  ext i j
  change σ*hodgeTwo g (fun y=>c • F y) x i j=c*(σ*hodgeTwo g F x i j)
  unfold hodgeTwo
  simp only [Q]
  simp_rw [show ∀ a b : ℝ, a*(c*b)=c*(a*b) from fun a b=>by ring,←Finset.mul_sum]
  ring

theorem rest_mass_actual_signed_hodge_chart_covariance
    (g F : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (a b : ℝ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hg : (g (f x)).det<0) (hJ : 0<a*b*(actualChartJacobian f x).det) :
    restWrittenSignedDual b (actualCoordinatePull f g) (actualCoordinatePull f F) x=
      actualCoordinatePull f (restWrittenSignedDual a g F) x := by
  let J := actualChartJacobian f x
  have J0 : J.det≠0 := by
    intro h
    change 0<a*b*J.det at hJ
    rw [h,mul_zero] at hJ
    exact lt_irrefl _ hJ
  let G := actualCoordinatePull f g
  let B := actualCoordinatePull f F
  have hG := actual_coordinatePull_negative_det g f x hg (isUnit_iff_ne_zero.mpr J0)
  have eq := physicalPointDual_covariant (g (f x)) (G x) (F (f x)) (B x) J b a hb ha hg hG rfl rfl (by rwa [mul_comm b a])
  have read (g F : Cov2) (σ : ℝ) (y : SpaceTimeModel) :
      physicalPointDual (g y) (F y) σ=restWrittenSignedDual σ g F y := by
    ext i j
    exact physicalPointDual_eq_coord g F y σ i j
  rw [read,read] at eq
  exact eq

#print axioms rest_mass_actual_time_Killing_two_true_rest_scale
#print axioms rest_mass_actual_signed_hodge_source_constant
#print axioms rest_mass_actual_signed_hodge_chart_covariance
end
end EMClassification.Tod3.RestHarmonic
