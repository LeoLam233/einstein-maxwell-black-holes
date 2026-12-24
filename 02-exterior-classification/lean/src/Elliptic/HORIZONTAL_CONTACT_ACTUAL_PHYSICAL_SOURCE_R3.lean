import TOD4_HORIZONTAL_CONTACT_ACTUAL_ROUGH_LOG_R7
import TOD4_HORIZONTAL_CONTACT_ACTUAL_GRADIENT_READ_R2

/-! Local C30R contact spatial regularity and the physical source
on the same density and the same q. The source is generated
from the physical divergence; it is not an extra weak assumption. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

/-- Use the nonsingular matrix inverse, never the pointwise Pi inverse. -/
def actualHorizontalInverseMetric (h : SpaceModel→Matrix Ix3 Ix3 ℝ) (x : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  (h x)⁻¹

theorem actualContact_written_coefficients_smooth
    (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ)
    (C : ℝ) (U : Set SpaceModel) (hU : IsOpen U)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun x=>H x i j) U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hN : ContDiffOn ℝ ∞ N U)
    (hN₀ : ∀ x∈U,N x≠0) (hq : ContDiffOn ℝ ∞ q U)
    (hZ : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) U) :
    (∀ i,ContDiffOn ℝ ∞ (fun x=>contactCoordinateFlux H ρ N q Z x i) U) ∧
    ContDiffOn ℝ ∞ (fun x=>∑ i : Ix3,contactCoordinateSourceDrift H ρ q C x i*
      fderiv ℝ q x (horizontalSpatialAxis i)) U ∧
    (∀ i,ContDiffOn ℝ ∞ (fun x=>contactCoordinateSourceDrift H ρ q C x i) U) := by
  have D : ContDiffOn ℝ ∞ (fderiv ℝ q) U := hq.fderiv_of_isOpen hU (by simp)
  have hD (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>fderiv ℝ q x (horizontalSpatialAxis i)) U :=
    D.clm_apply contDiffOn_const
  have hW (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>contactCoordinateRaised H q x i) U :=
    by
      unfold contactCoordinateRaised
      apply ContDiffOn.sum
      intro j _
      exact (hH i j).mul (hD j)
  have hC (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>contactCoordinateSourceDrift H ρ q C x i) U :=
    (hρ.mul contDiffOn_const).mul (hW i)
  have hL : ContDiffOn ℝ ∞ (fun x=>∑ i : Ix3,contactCoordinateSourceDrift H ρ q C x i*
      fderiv ℝ q x (horizontalSpatialAxis i)) U :=
    by
      apply ContDiffOn.sum
      intro i _
      exact (hC i).mul (hD i)
  refine ⟨?_,hL,hC⟩
  intro i
  have hDen : ContDiffOn ℝ ∞ (fun x=>(2:ℝ)*N x) U := contDiffOn_const.mul hN
  have hπ : ContDiffOn ℝ ∞ (fun x=>ρ x/(2*N x)) U :=
    hρ.div hDen (fun x hx=>mul_ne_zero (by norm_num) (hN₀ x hx))
  exact hπ.mul ((hW i).add ((contDiffOn_const.mul hq).mul (hZ i)))

theorem actualContact_coordinate_right_of_physical_divergence
    (h : SpaceModel→Matrix Ix3 Ix3 ℝ) (ρ N q d : SpaceModel→ℝ)
    (Z : SpaceModel→Ix3→ℝ) (C : ℝ) (U : Set SpaceModel)
    (hρ₀ : ∀ x∈U,0≤ρ x)
    (hFrame : ∀ x∈U,∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h x*E=1 ∧
      d x≤C*Tod3.PairedGeometry.sq3 (E.transpose *ᵥ fun i=>fderiv ℝ q x (horizontalSpatialAxis i)))
    (hDiv : ∀ y∈U,(∑ i : Ix3,fderiv ℝ (fun z=>contactCoordinateFlux (actualHorizontalInverseMetric h) ρ N q Z z i) y
        (horizontalSpatialAxis i))=ρ y*d y) :
    ∀ y∈U,(∑ i : Ix3,fderiv ℝ (fun z=>contactCoordinateFlux (actualHorizontalInverseMetric h) ρ N q Z z i) y
      (horizontalSpatialAxis i))≤∑ i : Ix3,contactCoordinateSourceDrift (actualHorizontalInverseMetric h) ρ q C y i*
        fderiv ℝ q y (horizontalSpatialAxis i) := by
  intro y hy
  obtain ⟨E,hE,hGram,p⟩ := hFrame y hy
  rw [hDiv _ hy]
  simpa only [contactCoordinateSourceDrift,contactCoordinateRaised,actualHorizontalInverseMetric,Matrix.mulVec,dotProduct] using
    actualContact_right_from_same_frame (h y) E hE hGram
    (fun i=>fderiv ℝ q y (horizontalSpatialAxis i)) (ρ y) C (d y) (hρ₀ y hy) p

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualContact_written_coefficients_smooth
#print axioms EMClassification.Tod4.actualContact_coordinate_right_of_physical_divergence