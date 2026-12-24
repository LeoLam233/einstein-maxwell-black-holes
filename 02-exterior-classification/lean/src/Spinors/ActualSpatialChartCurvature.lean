import integration_tod3.SpinActualSpatialChartRawCurvature
import integration_tod3.SpinActualMarkedDiracSmooth

/-! Curvature and Ricci of an actual nonlinear written coordinate
change. The inverse-Jacobian differentiation, Hessian terms,
and exact Ricci contraction are all in the same original charts. -/
namespace EMClassification.Tod3.SpatialChartCovariance
open Set Filter SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_written_partial_add (f g : SpaceModel→ℝ) (x : SpaceModel) (d : Ix3)
    (F : DifferentiableAt ℝ f x) (G : DifferentiableAt ℝ g x) :
    normCutSpatialPartial (fun y=>f y+g y) x d=
      normCutSpatialPartial f x d+normCutSpatialPartial g x d := by
  have H := (F.hasFDerivAt.add G.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>f y+g y) x=_ at H
  rw [normCutSpatialPartial,H]
  rfl

theorem actual_normCutSpatialPartial_smoothCoefficients
    (q : SpaceModel→ℝ) (V : Set SpaceModel) (O : IsOpen V) (Q : ContDiffOn ℝ ∞ q V) (i : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>normCutSpatialPartial q y i) V :=
  ((Q.fderiv_of_isOpen O (by simp : ∞+1≤∞))).clm_apply contDiffOn_const

theorem actual_matrixChartPartial_add (A B : SpaceModel→Mat) (x : SpaceModel) (d : Ix3)
    (hA : ∀ a b,DifferentiableAt ℝ (fun y=>A y a b) x)
    (hB : ∀ a b,DifferentiableAt ℝ (fun y=>B y a b) x) :
    matrixChartPartial (fun y=>A y+B y) x d=matrixChartPartial A x d+matrixChartPartial B x d := by
  ext a b
  exact actual_written_partial_add (fun y=>A y a b) (fun y=>B y a b) x d (hA a b) (hB a b)

theorem actual_chartJacobian_smoothOn (f : SpaceModel→SpaceModel) (V : Set SpaceModel)
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>actualChartJacobian f y a b) V := by
  have s : ContDiffOn ℝ ∞ (fun y=>f y a) V := (axisRead a).contDiff.comp_contDiffOn hf
  exact actual_normCutSpatialPartial_smoothCoefficients _ V hV s b

theorem actual_coordinatePull_symmetric
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (h : ∀ y,(g y).transpose=g y) (x : SpaceModel) :
    (actualCoordinatePull f g x).transpose=actualCoordinatePull f g x := by
  unfold actualCoordinatePull
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,h,mul_assoc]

set_option maxHeartbeats 4000000 in
theorem actual_coordinate_curvature_pull
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (V Ω : Set SpaceModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f V) (fΩ : MapsTo f V Ω)
    (hJ : ∀ y∈V,IsUnit (actualChartJacobian f y).det)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (hs : ∀ y∈Ω,(g y).transpose=g y)
    (hdet : ∀ y∈Ω,IsUnit (g y).det)
    (x : SpaceModel) (hx : x∈V) (i j : Ix3) :
    actualCurvatureSlots (actualCoordinatePull f g) x i j=
      pulledCurvatureSlots (actualChartJacobian f x) (actualChartJacobian f x)⁻¹
        (actualCurvatureSlots g (f x)) i j := by
  let G := actualCoordinatePull f g
  let J := actualChartJacobian f
  let R := fun y=>(J y)⁻¹
  let U := fun i y=>matrixChartPartial J y i
  let C := fun i y=>oldConnectionInNewDirections f g y i
  let X := fun i y=>gaugeΓ (J y) (R y) (C i y) (U i y)
  have hG (y : SpaceModel) (hy : y∈Ω) : ∀ᶠ z in 𝓝 y,(g z).transpose=g z :=
    (hΩ.eventually_mem hy).mono hs
  have gD (y : SpaceModel) (hy : y∈Ω) (a b : Ix3) :
      DifferentiableAt ℝ (fun z=>g z a b) y :=
    ((hg a b y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have F (y : SpaceModel) (hy : y∈V) : ContDiffAt ℝ 2 f y :=
    ((hf y hy).contDiffAt (hV.mem_nhds hy)).of_le (by simp)
  have conn (y : SpaceModel) (hy : y∈V) (d : Ix3) : connectionSlots G y d=X d y :=
    actual_coordinate_Christoffel_gauge g f y (F y hy) (hJ y hy)
      (hG (f y) (fΩ hy)) (hdet (f y) (fΩ hy)) (gD (f y) (fΩ hy)) d
  have hVev : ∀ᶠ y in 𝓝 x,y∈V := hV.mem_nhds hx
  have hJev : ∀ᶠ y in 𝓝 x,IsUnit (J y).det := hVev.mono hJ
  have hJR : J x*R x=1 := Matrix.mul_nonsing_inv _ (hJ x hx)
  have Js : ∀ a b,ContDiffOn ℝ ∞ (fun y=>J y a b) V := actual_chartJacobian_smoothOn f V hV hf
  have Jd (a b : Ix3) : DifferentiableAt ℝ (fun y=>J y a b) x :=
    ((Js a b x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have Rd (a b : Ix3) : DifferentiableAt ℝ (fun y=>R y a b) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn V J Js
      (fun y hy=>isUnit_iff_ne_zero.mp (hJ y hy)) a b x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have Ud (d a b : Ix3) : DifferentiableAt ℝ (fun y=>U d y a b) x :=
    ((actual_normCutSpatialPartial_smoothCoefficients (fun y=>J y a b) V hV (Js a b) d x hx).contDiffAt
      (hV.mem_nhds hx)).differentiableAt (by simp)
  have C₀ (a b c : Ix3) : DifferentiableAt ℝ (fun z=>connectionSlots g z a b c) (f x) :=
    by
      exact ((actual_native_spin_christoffel_smooth_on_det Ω hΩ g hg
      (fun y hy=>isUnit_iff_ne_zero.mp (hdet y hy)) a b c (f x) (fΩ hx)).contDiffAt
        (hΩ.mem_nhds (fΩ hx))).differentiableAt (by simp)
  have Cd (d a b : Ix3) : DifferentiableAt ℝ (fun y=>C d y a b) x :=
    actual_oldConnectionInNewDirections_diff g f x d (F x hx) C₀ a b
  have symU : matrixChartPartial (U j) x i=matrixChartPartial (U i) x j := by
    ext a b
    exact actual_scalarChartPartial_second_symm (fun y=>J y a b) x
      (((Js a b x hx).contDiffAt (hV.mem_nhds hx)).of_le (by simp)) i j
  have rD (a : Ix3) : matrixChartPartial R x a= -(R x*U a x*R x) :=
    actual_matrixChartPartial_inv J x a Jd Rd hJev
  have A (a b : Ix3) :
      matrixChartPartial (fun y=>connectionSlots G y b) x a=
        gaugeΓJet (J x) (R x) (C a x) (C b x) (U a x) (U b x)
          (matrixChartPartial (C b) x a) (matrixChartPartial (U b) x a) := by
    have conv : matrixChartPartial (fun y=>connectionSlots G y b) x a=matrixChartPartial (X b) x a := by
      ext r s
      have E : (fun y=>connectionSlots G y b r s)=ᶠ[𝓝 x] (fun y=>X b y r s) :=
        hVev.mono (fun y hy=>congrArg (fun M : Mat=>M r s) (conn y hy b))
      change normCutSpatialPartial (fun y=>connectionSlots G y b r s) x a=normCutSpatialPartial (fun y=>X b y r s) x a
      unfold normCutSpatialPartial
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

#print axioms actual_chartJacobian_smoothOn
#print axioms actual_coordinate_curvature_pull
end
end EMClassification.Tod3.SpatialChartCovariance