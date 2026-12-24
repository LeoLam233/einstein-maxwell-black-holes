import TOD4_HORIZONTAL_CONTACT_SAME_WEAK_BALL
import TOD4_HORIZONTAL_CONTACT_PHYSICAL_ELLIPTIC_R3
import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_SOURCE_R3

/-! Uniform physical weak inputs on the one actual test ball.
The coefficients are still the original inverse metric, drift
and source, and the extension agrees with q in every germ. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

theorem actualHorizontalContact_same_chart_coefficients
    (h : SpatialCov2) (ρ N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ)
    (C r : ℝ) (P : ActualHorizontalContactWeakBall (actualHorizontalInverseMetric h) ρ N q Z C r)
    (U : Set SpaceModel) (hU : IsOpen U)
    (hKU : closedBall (0:SpaceModel) r⊆U)
    (hI : ∀ i j,ContDiffOn ℝ ∞ (fun x=>(h x)⁻¹ i j) U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hN : ContDiffOn ℝ ∞ N U)
    (hρ₀ : ∀ x∈U,0<ρ x) (hN₀ : ∀ x∈U,0<N x)
    (hq : ContDiffOn ℝ ∞ q U) (hZ : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) U)
    (hFrame : ∀ x∈U,∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h x*E=1) :
    let K := closedBall (0:SpaceModel) r
    let μ := (volume : Measure SpaceModel).restrict K
    let A := actualContactPrincipalMatrix (actualHorizontalInverseMetric h) ρ N
    let b := contactCoordinateFluxDrift ρ N Z
    let c := contactCoordinateSourceDrift (actualHorizontalInverseMetric h) ρ P.v C
    ∃ ell>0,∃ M≥0,∃ B≥0,∃ J≥0,
      (∀ i j,AEStronglyMeasurable (fun x=>A x i j) μ) ∧
      (∀ i,AEStronglyMeasurable (fun x=>b x i) μ) ∧
      (∀ i,AEStronglyMeasurable (fun x=>c x i) μ) ∧
      (∀ᵐ x ∂μ,∀ i j,|A x i j|≤M) ∧
      (∀ᵐ x ∂μ,∀ i,|b x i|≤B) ∧
      (∀ᵐ x ∂μ,∀ i,|c x i|≤J) ∧
      (∀ᵐ x ∂μ,∀ a : SpaceModel,ell*‖a‖^2≤∑ i : Ix3,(∑ j : Ix3,A x i j*a j)*a i) := by
  dsimp only
  let K := closedBall (0:SpaceModel) r
  let μ := (volume : Measure SpaceModel).restrict K
  let A := actualContactPrincipalMatrix (actualHorizontalInverseMetric h) ρ N
  let b := contactCoordinateFluxDrift ρ N Z
  let c := contactCoordinateSourceDrift (actualHorizontalInverseMetric h) ρ P.v C
  have k : IsCompact K := isCompact_closedBall _ _
  have ha (i j : Ix3) : ContinuousOn (fun x=>A x i j) K := by
    exact ((hρ.continuousOn.mono hKU).div (continuousOn_const.mul (hN.continuousOn.mono hKU))
      (fun x hx=>mul_ne_zero (by norm_num) (hN₀ x (hKU hx)).ne')).mul ((hI i j).continuousOn.mono hKU)
  have hb (i : Ix3) : ContinuousOn (fun x=>b x i) K := by
    exact ((hρ.continuousOn.mono hKU).div (hN.continuousOn.mono hKU)
      (fun x hx=>(hN₀ x (hKU hx)).ne')).mul ((hZ i).continuousOn.mono hKU)
  have hc (i : Ix3) : ContinuousOn (fun x=>c x i) K := by
    have R := (actualContact_written_coefficients_smooth (actualHorizontalInverseMetric h) ρ N q Z C U hU
      hI hρ hN (fun x hx=>(hN₀ x hx).ne') hq hZ).2.2 i
    apply (R.continuousOn.mono hKU).congr
    intro x hx
    have e : fderiv ℝ P.v x=fderiv ℝ q x := (P.same x hx).fderiv_eq
    simp only [c,contactCoordinateSourceDrift,contactCoordinateRaised,e]
  obtain ⟨ell,hell,hEll⟩ := actualContact_principal_elliptic_on_compact h ρ N K k
    (hρ.continuousOn.mono hKU) (hN.continuousOn.mono hKU)
    (fun x hx=>hρ₀ x (hKU hx)) (fun x hx=>hN₀ x (hKU hx))
    (fun i j=>(hI i j).continuousOn.mono hKU) (fun x hx=>hFrame x (hKU hx))
  obtain ⟨M,hM,MA⟩ := horizon_finite_family_uniform_bound_on_compact
    (fun ij : Ix3×Ix3=>fun x=>A x ij.1 ij.2) k (fun i=>ha i.1 i.2)
  obtain ⟨B,hB,Mb⟩ := horizon_finite_family_uniform_bound_on_compact (fun i x=>b x i) k hb
  obtain ⟨J,hJ,Mc⟩ := horizon_finite_family_uniform_bound_on_compact (fun i x=>c x i) k hc
  have AK : ∀ᵐ x ∂μ,x∈K := ae_restrict_mem measurableSet_closedBall
  refine ⟨ell,hell,M,hM,B,hB,J,hJ,
    fun i j=>(ha i j).aestronglyMeasurable measurableSet_closedBall,
    fun i=>(hb i).aestronglyMeasurable measurableSet_closedBall,
    fun i=>(hc i).aestronglyMeasurable measurableSet_closedBall,?_,?_,?_,?_⟩
  · exact AK.mono (fun x hx i j=>MA (i,j) x hx)
  · exact AK.mono (fun x hx i=>Mb i x hx)
  · exact AK.mono (fun x hx i=>Mc i x hx)
  · exact AK.mono (fun x hx a=>hEll x hx a)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContact_same_chart_coefficients