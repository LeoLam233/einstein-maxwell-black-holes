import TOD4_GRAPH_ACTUAL_OUTER_FLAT_HEIGHT_SOURCE_SAME_GRAPH_R3
import integration_tod3.RestActualOuterHeightNewtonRate

open Set Filter Function Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

private theorem outerSameSourceBound (f : Ix3→ℝ) (K : ℝ) (p : ∀ i,|f i|≤K) :
    |∑ i : Ix3,f i|≤3*K := by
  calc
    _ ≤ ∑ i : Ix3,|f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Ix3,K := Finset.sum_le_sum (fun i _=>p i)
    _ = _ := by simp

private theorem outerAbsSub (a b : ℝ) : |a-b|≤|a|+|b| := by
  simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le a (0:ℝ) b

/-- Same graph source has the genuine radial gain after exact
harmonic-time cancellation. Pointwise graph jets are those of v;
there is no change of the perturbation, source or Laplacian. -/
theorem actualGraph_outer_same_true_flat_Laplace_source_price
    (γ : SpatialCov2) (v ζ : SpaceModel→ℝ) (θ : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (x1 : 1≤‖x‖) (K : ℝ) (K0 : 0≤K)
    (ζ₀ : 0<ζ x) (ζd : DifferentiableAt ℝ ζ x)
    (aD : ∀ i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)
    (vD : ∀ j,DifferentiableAt ℝ (graphDir (endUnitAxis j) v) x) :
    let r := ‖x‖
    let U := actualGraphOuterWeightedGradient γ v
    let B := actualGraphOuterRaisedShift γ θ
    (∀ i,DifferentiableAt ℝ (fun y=>U y i) x) →
    (∀ i,DifferentiableAt ℝ (fun y=>B y i) x) →
    actualHorizontalIntrinsicDivergence γ B x=0 →
    actualHorizontalIntrinsicDivergence γ (fun y i=>ζ y*(U y i+B y i)) x=0 →
    (∀ i j,|((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j|≤K*r^(-2:ℝ)) →
    (∀ i j,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i|≤K*r^(-3:ℝ)) →
    (∀ i j,|normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i|≤K*r^(-3:ℝ)) →
    (∀ i j,|graphCoreHessian v x i j|≤K*r^(-(5/2):ℝ)) →
    (∀ j,|graphDir (endUnitAxis j) v x|≤K*r^(-(3/2):ℝ)) →
    (∀ j,|U x j|≤K*r^(-(3/2):ℝ)) →
    (∀ j,|B x j|≤K*r^(-(3/2):ℝ)) →
    (∀ i,|normCutSpatialPartial ζ x i/ζ x|≤K*r^(-2:ℝ)) →
    |graphCoreLaplacian v x|≤33*K^2*r^(-(7/2):ℝ) := by
  intro r U B uD bD hθ hM mA mD mΓ V2 V1 U1 B1 Z1
  have r0 : 0<r := zero_lt_one.trans_le x1
  let P := K^2*r^(-(7/2):ℝ)
  have prod (a b p q : ℝ) (h : p+q≤(-(7/2):ℝ))
      (ap : |a|≤K*r^p) (bq : |b|≤K*r^q) : |a*b|≤P := by
    calc
      _ ≤ (K*r^p)*(K*r^q) := by
        rw [abs_mul]
        exact mul_le_mul ap bq (abs_nonneg _) (mul_nonneg K0 (Real.rpow_nonneg r0.le _))
      _ = K^2*r^(p+q) := by rw [Real.rpow_add r0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 h) (sq_nonneg _)
  have m₁ (i j : Ix3) :
      |(((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j)*graphCoreHessian v x i j|≤P :=
    prod _ _ (-2) (-(5/2)) (by norm_num) (mA i j) (V2 i j)
  have m₂ (i j : Ix3) :
      |normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i*graphDir (endUnitAxis j) v x|≤P :=
    prod _ _ (-3) (-(3/2)) (by norm_num) (mD i j) (V1 j)
  have m₃ (i j : Ix3) :
      |normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i*U x j|≤P :=
    prod _ _ (-3) (-(3/2)) (by norm_num) (mΓ i j) (U1 j)
  have m₄ (i : Ix3) : |(normCutSpatialPartial ζ x i/ζ x)*(U x i+B x i)|≤2*P := by
    rw [mul_add]
    have L := prod _ _ (-2) (-(3/2)) (by norm_num) (Z1 i) (U1 i)
    have R := prod _ _ (-2) (-(3/2)) (by norm_num) (Z1 i) (B1 i)
    exact (abs_add_le _ _).trans (by linarith only [L,R])
  have E : |actualGraphOuterOrbitLaplacianError γ v x|≤27*P := by
    unfold actualGraphOuterOrbitLaplacianError
    have p (i j : Ix3) :
        |(((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j)*graphCoreHessian v x i j-
          normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i*graphDir (endUnitAxis j) v x|≤2*P :=
      (outerAbsSub _ _).trans (by linarith only [m₁ i j,m₂ i j])
    have d (i : Ix3) := outerSameSourceBound _ (2*P) (p i)
    have j (i : Ix3) := outerSameSourceBound _ P (m₃ i)
    let A (i : Ix3) := ∑ j : Ix3,((((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j)*graphCoreHessian v x i j-
      normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i*graphDir (endUnitAxis j) v x)
    let B' (i : Ix3) := ∑ k : Ix3,normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis k) i*U x k
    have row (i : Ix3) : |A i-B' i|≤9*P :=
      (outerAbsSub _ _).trans (by
        change |A i|+|B' i|≤9*P
        have l : |A i|≤3*(2*P) := d i
        have r : |B' i|≤3*P := j i
        linarith only [l,r])
    change |∑ i : Ix3,(A i-B' i)|≤27*P
    exact (outerSameSourceBound (fun i=>A i-B' i) (9*P) row).trans (by linarith)
  have Z := outerSameSourceBound _ (2*P) m₄
  have R := actualGraph_outer_flat_height_source_after_same_harmonic_cancellation
    γ v ζ θ x ζ₀ ζd aD vD uD bD hθ hM
  change graphCoreLaplacian v x = _ at R
  rw [R]
  exact (outerAbsSub _ _).trans (by dsimp only [P] at E Z; linarith only [E,Z])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_outer_same_true_flat_Laplace_source_price