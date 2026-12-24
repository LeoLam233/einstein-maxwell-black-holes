import integration_tod3.StationaryActualCoordinateRawCurvature
import integration_tod3.StationaryActualGenericChartMetric

/-! Curvature and Ricci of an actual nonlinear written coordinate
change. The inverse-Jacobian differentiation, Hessian terms,
and exact Ricci contraction are all in the same original charts. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_matrixChartPartial_add (A B : SpaceTimeModel→Mat) (x : SpaceTimeModel) (d : Ix4)
    (hA : ∀ a b,DifferentiableAt ℝ (fun y=>A y a b) x)
    (hB : ∀ a b,DifferentiableAt ℝ (fun y=>B y a b) x) :
    matrixChartPartial (fun y=>A y+B y) x d=matrixChartPartial A x d+matrixChartPartial B x d := by
  ext a b
  exact actual_written_partial_add (fun y=>A y a b) (fun y=>B y a b) x d (hA a b) (hB a b)

theorem actual_chartJacobian_smoothOn (f : SpaceTimeModel→SpaceTimeModel) (V : Set SpaceTimeModel)
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (a b : Ix4) :
    ContDiffOn ℝ ∞ (fun y=>actualChartJacobian f y a b) V := by
  have s : ContDiffOn ℝ ∞ (fun y=>f y a) V := (axisRead a).contDiff.comp_contDiffOn hf
  exact actual_chartPartial_smoothCoefficients _ V hV s b

theorem actual_coordinatePull_symmetric
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (h : ∀ y,(g y).transpose=g y) (x : SpaceTimeModel) :
    (actualCoordinatePull f g x).transpose=actualCoordinatePull f g x := by
  unfold actualCoordinatePull
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,h,mul_assoc]

theorem actual_Christoffel_torsion_of_matrix_symm
    (g : Cov2) (h : ∀ y,(g y).transpose=g y) (x : SpaceTimeModel) (a b c : Ix4) :
    christoffel g x a b c=christoffel g x a c b := by
  have e : (fun y=>g y b c)=(fun y=>g y c b) :=
    funext (fun y=>congrArg (fun M : Mat=>M c b) (h y))
  unfold christoffel
  rw [e]
  rw [show (∑ k,((g x)⁻¹ : Mat) a k*(chartPartial (fun y=>g y k c) x b+
        chartPartial (fun y=>g y k b) x c-chartPartial (fun y=>g y c b) x k))=
      ∑ k,((g x)⁻¹ : Mat) a k*(chartPartial (fun y=>g y k b) x c+
        chartPartial (fun y=>g y k c) x b-chartPartial (fun y=>g y c b) x k) by
    apply Finset.sum_congr rfl; intro k _; ring]

set_option maxHeartbeats 950000 in
theorem actual_coordinate_curvature_pull
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f V) (fΩ : MapsTo f V Ω)
    (hJ : ∀ y∈V,IsUnit (actualChartJacobian f y).det)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (hs : ∀ y,(g y).transpose=g y)
    (hdet : ∀ y∈Ω,IsUnit (g y).det)
    (x : SpaceTimeModel) (hx : x∈V) (i j : Ix4) :
    actualCurvatureSlots (actualCoordinatePull f g) x i j=
      pulledCurvatureSlots (actualChartJacobian f x) (actualChartJacobian f x)⁻¹
        (actualCurvatureSlots g (f x)) i j := by
  let G := actualCoordinatePull f g
  let J := actualChartJacobian f
  let R := fun y=>(J y)⁻¹
  let U := fun i y=>matrixChartPartial J y i
  let C := fun i y=>oldConnectionInNewDirections f g y i
  let X := fun i y=>gaugeΓ (J y) (R y) (C i y) (U i y)
  have hG (y : SpaceTimeModel) (hy : y∈Ω) : MetricConnectionAt g y :=
    actual_genericChartMetricConnectionAt g Ω hΩ hg
      (fun z a b=>congrArg (fun M : Mat=>M b a) (hs z))
      (fun z hz=>isUnit_iff_ne_zero.mp (hdet z hz)) y hy
  have gD (y : SpaceTimeModel) (hy : y∈Ω) (a b : Ix4) :
      DifferentiableAt ℝ (fun z=>g z a b) y :=
    ((hg a b y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have F (y : SpaceTimeModel) (hy : y∈V) : ContDiffAt ℝ 2 f y :=
    ((hf y hy).contDiffAt (hV.mem_nhds hy)).of_le (by simp)
  have conn (y : SpaceTimeModel) (hy : y∈V) (d : Ix4) : connectionSlots G y d=X d y :=
    actual_coordinate_Christoffel_gauge g f y (F y hy) (hJ y hy)
      (hG (f y) (fΩ hy)) (hdet (f y) (fΩ hy)) (gD (f y) (fΩ hy)) d
  have hVev : ∀ᶠ y in 𝓝 x,y∈V := hV.mem_nhds hx
  have hJev : ∀ᶠ y in 𝓝 x,IsUnit (J y).det := hVev.mono hJ
  have hJR : J x*R x=1 := Matrix.mul_nonsing_inv _ (hJ x hx)
  have Js : ∀ a b,ContDiffOn ℝ ∞ (fun y=>J y a b) V := actual_chartJacobian_smoothOn f V hV hf
  have Jd (a b : Ix4) : DifferentiableAt ℝ (fun y=>J y a b) x :=
    ((Js a b x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have Rd (a b : Ix4) : DifferentiableAt ℝ (fun y=>R y a b) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn V J Js
      (fun y hy=>isUnit_iff_ne_zero.mp (hJ y hy)) a b x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have Ud (d a b : Ix4) : DifferentiableAt ℝ (fun y=>U d y a b) x :=
    ((actual_chartPartial_smoothCoefficients (fun y=>J y a b) V hV (Js a b) d x hx).contDiffAt
      (hV.mem_nhds hx)).differentiableAt (by simp)
  have C₀ (a b c : Ix4) : DifferentiableAt ℝ (fun z=>connectionSlots g z a b c) (f x) :=
    by
      change DifferentiableAt ℝ (fun z=>christoffel g z b a c) (f x)
      exact ((actual_chartWrittenChristoffel_smooth g Ω hΩ hg
      (fun y hy=>isUnit_iff_ne_zero.mp (hdet y hy)) b a c (f x) (fΩ hx)).contDiffAt
        (hΩ.mem_nhds (fΩ hx))).differentiableAt (by simp)
  have Cd (d a b : Ix4) : DifferentiableAt ℝ (fun y=>C d y a b) x :=
    actual_oldConnectionInNewDirections_diff g f x d (F x hx) C₀ a b
  have symU : matrixChartPartial (U j) x i=matrixChartPartial (U i) x j := by
    ext a b
    exact actual_scalarChartPartial_second_symm (fun y=>J y a b) x
      (((Js a b x hx).contDiffAt (hV.mem_nhds hx)).of_le (by simp)) i j
  have rD (a : Ix4) : matrixChartPartial R x a= -(R x*U a x*R x) :=
    actual_matrixChartPartial_inv J x a Jd Rd hJev
  have A (a b : Ix4) :
      matrixChartPartial (fun y=>connectionSlots G y b) x a=
        gaugeΓJet (J x) (R x) (C a x) (C b x) (U a x) (U b x)
          (matrixChartPartial (C b) x a) (matrixChartPartial (U b) x a) := by
    have conv : matrixChartPartial (fun y=>connectionSlots G y b) x a=matrixChartPartial (X b) x a := by
      ext r s
      have E : (fun y=>connectionSlots G y b r s)=ᶠ[𝓝 x] (fun y=>X b y r s) :=
        hVev.mono (fun y hy=>congrArg (fun M : Mat=>M r s) (conn y hy b))
      change chartPartial (fun y=>connectionSlots G y b r s) x a=chartPartial (fun y=>X b y r s) x a
      unfold chartPartial
      rw [E.fderiv_eq]
    rw [conv]
    unfold X gaugeΓ gaugeΓJet
    rw [actual_matrixChartPartial_add _ _ x a
      (actual_matrixChartDiff_mul _ _ x (actual_matrixChartDiff_mul _ _ x Rd (Cd b)) Jd)
      (actual_matrixChartDiff_mul _ _ x Rd (Ud b)),
      actual_matrixChartPartial_mul (fun y=>R y*C b y) J x a
        (actual_matrixChartDiff_mul _ _ x Rd (Cd b)) Jd,
      actual_matrixChartPartial_mul R (C b) x a Rd (Cd b),
      actual_matrixChartPartial_mul R (U b) x a Rd (Ud b),rD a]
    change (_+_)+(_+_)=_
    unfold U
    noncomm_ring
  have R0 : actualCurvatureSlots G x i j=
      matrixChartPartial (fun y=>connectionSlots G y j) x i-
        matrixChartPartial (fun y=>connectionSlots G y i) x j+
          connectionSlots G x i*connectionSlots G x j-connectionSlots G x j*connectionSlots G x i := by
    unfold actualCurvatureSlots
    congr 2
  have raw := actual_oldConnection_antisym_and_commutator g f x i j (F x hx) C₀
  have cv := actual_gauge_change_curvature (J x) (R x) (C i x) (C j x) (U i x) (U j x)
    (matrixChartPartial (C j) x i) (matrixChartPartial (C i) x j)
    (matrixChartPartial (U j) x i) (matrixChartPartial (U i) x j) hJR symU
  rw [R0,A i j,A j i,conn x hx i,conn x hx j]
  change _=(R x)*(∑ a,∑ b,(J x a i*J x b j) • actualCurvatureSlots g (f x) a b)*(J x)
  rw [cv,raw]

theorem actual_coordinate_Ricci_pull
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f V) (fΩ : MapsTo f V Ω)
    (hJ : ∀ y∈V,IsUnit (actualChartJacobian f y).det)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (hs : ∀ y,(g y).transpose=g y)
    (hdet : ∀ y∈Ω,IsUnit (g y).det)
    (x : SpaceTimeModel) (hx : x∈V) (i j : Ix4) :
    ricci (actualCoordinatePull f g) x i j=
      ((actualChartJacobian f x).transpose*Matrix.of (ricci g (f x))*actualChartJacobian f x) i j := by
  let J := actualChartJacobian f x
  let R := J⁻¹
  let A := actualCurvatureSlots g (f x)
  rw [actual_Ricci_is_curvature_trace (actualCoordinatePull f g) x i j
    (fun y=>actual_Christoffel_torsion_of_matrix_symm (actualCoordinatePull f g)
      (actual_coordinatePull_symmetric g f hs) y)]
  have H (a b : Ix4) :
      actualCurvatureSlots (actualCoordinatePull f g) x a b=pulledCurvatureSlots J R A a b :=
    actual_coordinate_curvature_pull g f V Ω hV hΩ hf fΩ hJ hg hs hdet x hx a b
  simp_rw [H]
  rw [actual_pulled_curvature_Ricci_trace J R A (Matrix.mul_nonsing_inv _ (hJ x hx))]
  have e : Matrix.of (fun a b=>∑ c,A c b c a)=Matrix.of (ricci g (f x)) := by
    ext a b
    exact (actual_Ricci_is_curvature_trace g (f x) a b (actual_Christoffel_torsion_of_matrix_symm g hs)).symm
  rw [e]

#print axioms actual_coordinate_curvature_pull
#print axioms actual_coordinate_Ricci_pull
end
end EMClassification.Tod3.ChartCovariance

