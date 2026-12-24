import TOD4_HORIZONTAL_CONTACT_SAME_WEAK_BALL
import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_SOURCE_R3
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

/-! C30R first contact on the same physical quotient chart.
The only differential inequality is the one for the original
horizontal divergence of (dq+2qZ)/(2N). -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

def actualHorizontalContactIntrinsicCurrent
    (h : SpatialCov2) (N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  (contactCoordinateRaised (actualHorizontalInverseMetric h) q x i+2*q x*Z x i)/(2*N x)

theorem actualHorizontalContact_physical_density_and_weak
    (h : SpatialCov2) (N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ) (C r s R : ℝ)
    (hrs : r<s) (hs : 0<s) (hsR : s<R)
    (hh : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) (ball (0:SpaceModel) R))
    (hS : ∀ x∈ball (0:SpaceModel) R,(h x).transpose=h x)
    (hdet : ∀ x∈ball (0:SpaceModel) R,0<(h x).det)
    (hN : ContDiffOn ℝ ∞ N (ball (0:SpaceModel) R)) (hN₀ : ∀ x∈ball (0:SpaceModel) R,0<N x)
    (hq : ContDiffOn ℝ ∞ q (ball (0:SpaceModel) R)) (hq₀ : ∀ x∈ball (0:SpaceModel) R,0≤q x)
    (hZ : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) (ball (0:SpaceModel) R))
    (hE : ∀ x∈ball (0:SpaceModel) R,∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h x*E=1 ∧
      actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q Z) x≤
        C*Tod3.PairedGeometry.sq3 (E.transpose *ᵥ (fun i=>fderiv ℝ q x (horizontalSpatialAxis i)))) :
    Nonempty (ActualHorizontalContactWeakBall (actualHorizontalInverseMetric h)
      (actualHorizontalChartDensity h) N q Z C r) := by
  let U := ball (0:SpaceModel) R
  let ρ := actualHorizontalChartDensity h
  let J := actualHorizontalContactIntrinsicCurrent h N q Z
  have hI : ∀ i j,ContDiffOn ℝ ∞ (fun x=>(h x)⁻¹ i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U h hh (fun x hx=>(hdet x hx).ne')
  have hρ : ContDiffOn ℝ ∞ ρ U :=
    (actualMatrix_det_contDiffOn U h hh).sqrt (fun x hx=>(hdet x hx).ne')
  have hρ₀ (x : SpaceModel) (hx : x∈U) : 0<ρ x := Real.sqrt_pos.2 (hdet x hx)
  obtain ⟨hF,hL,_⟩ := actualContact_written_coefficients_smooth (actualHorizontalInverseMetric h) ρ N q Z C
    U isOpen_ball hI hρ hN (fun x hx=>(hN₀ x hx).ne') hq hZ
  have hJ (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>J x i) U := by
    have hQuot := (hF i).div hρ (fun x hx=>(hρ₀ x hx).ne')
    apply hQuot.congr
    intro x hx
    change J x i=contactCoordinateFlux (actualHorizontalInverseMetric h) ρ N q Z x i/ρ x
    unfold J actualHorizontalContactIntrinsicCurrent contactCoordinateFlux
    field_simp [(hρ₀ x hx).ne',(hN₀ x hx).ne']
  have hFC (i : Ix3) : (fun x=>contactCoordinateFlux (actualHorizontalInverseMetric h) ρ N q Z x i)=
      fun x=>ρ x*J x i := by
    funext x
    unfold J actualHorizontalContactIntrinsicCurrent contactCoordinateFlux
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  have hDiv (x : SpaceModel) (hx : x∈U) :
      (∑ i : Ix3,fderiv ℝ (fun z=>contactCoordinateFlux (actualHorizontalInverseMetric h) ρ N q Z z i) x
        (horizontalSpatialAxis i))=ρ x*actualHorizontalIntrinsicDivergence h J x := by
    simp_rw [hFC]
    exact actualHorizontal_density_divergence_true h J x (hdet x hx)
      (fun i j=>((hh i j).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      ((isOpen_ball.eventually_mem hx).mono hS)
      (fun i=>((hJ i).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
  exact actualHorizontalContact_make_same_weak_ball (actualHorizontalInverseMetric h) ρ N q Z C r s R hrs hs hsR hq hq₀
    hF hL (actualContact_coordinate_right_of_physical_divergence h ρ N q
      (actualHorizontalIntrinsicDivergence h J) Z C U (fun x hx=>(hρ₀ x hx).le) hE hDiv)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContact_physical_density_and_weak