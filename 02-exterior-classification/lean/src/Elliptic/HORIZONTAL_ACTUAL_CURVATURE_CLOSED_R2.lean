import TOD4_HORIZONTAL_MAXWELL_DENSITY_DIVERGENCE_R4
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The exact local projected curvature is dα, hence its actual
three-dimensional density divergence vanishes. This proves the
first clause following C30R (curvature) without a global Θ
primitive or global choice of any local time translation. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualSpatialCovector_curl_closed
    (α : SpatialOneSlots) (x : SpaceModel)
    (hA : ∀ k : Ix3,ContDiffAt ℝ (1+1) (fun y => α y k) x) :
    fderiv ℝ (fun y => spatialWrittenCurl α y 1 2) x (horizontalSpatialAxis 0) +
    fderiv ℝ (fun y => spatialWrittenCurl α y 2 0) x (horizontalSpatialAxis 1) +
    fderiv ℝ (fun y => spatialWrittenCurl α y 0 1) x (horizontalSpatialAxis 2) = 0 := by
  let e := horizontalSpatialAxis
  let D := fun k => fderiv ℝ (fun y => α y k)
  have hD (k : Ix3) : DifferentiableAt ℝ (D k) x :=
    ((hA k).fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hF (i j : Ix3) : DifferentiableAt ℝ (fun y => D j y (e i)) x :=
    (hD j).clm_apply (differentiableAt_const _)
  have hRow (k i j : Ix3) :
    fderiv ℝ (fun y => D j y (e i)) x (e k) = fderiv ℝ (D j) x (e k) (e i) := by
    have hL : HasFDerivAt (fun _ : SpaceModel => e i) 0 x :=
      hasFDerivAt_const (𝕜:=ℝ) (e i) x
    have h := congrArg (fun Q : SpaceModel→L[ℝ]ℝ => Q (e k))
      ((hD j).hasFDerivAt.clm_apply hL).fderiv
    simpa using h
  have hCurl (k i j : Ix3) :
    fderiv ℝ (fun y => spatialWrittenCurl α y i j) x (e k) =
      fderiv ℝ (D j) x (e k) (e i)-fderiv ℝ (D i) x (e k) (e j) := by
    change fderiv ℝ (fun y => D j y (e i)-D i y (e j)) x (e k) = _
    have h := congrArg (fun Q : SpaceModel→L[ℝ]ℝ => Q (e k))
      (((hF i j).hasFDerivAt.sub (hF j i).hasFDerivAt).fderiv)
    change fderiv ℝ (fun y => D j y (e i)-D i y (e j)) x (e k) =
      fderiv ℝ (fun y => D j y (e i)) x (e k)-fderiv ℝ (fun y => D i y (e j)) x (e k) at h
    rw [h,hRow,hRow]
  have sym (j k i : Ix3) : fderiv ℝ (D j) x (e k) (e i)=fderiv ℝ (D j) x (e i) (e k) :=
    (hA j).isSymmSndFDerivAt (by norm_num) (e k) (e i)
  change fderiv ℝ (fun y => spatialWrittenCurl α y 1 2) x (e 0) +
    fderiv ℝ (fun y => spatialWrittenCurl α y 2 0) x (e 1) +
    fderiv ℝ (fun y => spatialWrittenCurl α y 0 1) x (e 2) = 0
  rw [hCurl,hCurl,hCurl,sym 2 0 1,sym 1 0 2,sym 0 1 2]
  ring

def actualHorizontalCurvatureVector (ρ : SpaceModel→ℝ) (α : SpatialOneSlots) :
    SpaceModel→Ix3→ℝ := fun y => horizontalCurvatureDensityRead (ρ y) (spatialWrittenCurl α y)

theorem actualHorizontalCurvature_density_divergence_zero
    (ρ : SpaceModel→ℝ) (α : SpatialOneSlots) (x : SpaceModel)
    (hρ : ∀ᶠ y in 𝓝 x,ρ y≠0)
    (hA : ∀ k : Ix3,ContDiffAt ℝ (1+1) (fun y => α y k) x) :
    horizontalDensitizedDivergence ρ (actualHorizontalCurvatureVector ρ α) x=0 := by
  have he (i : Ix3) : (fun y => ρ y*actualHorizontalCurvatureVector ρ α y i) =ᶠ[𝓝 x]
      fun y => spatialWrittenCurl α y (horizontalCyclicFirst i) (horizontalCyclicSecond i) := by
    filter_upwards [hρ] with y hy
    change ρ y*(spatialWrittenCurl α y (horizontalCyclicFirst i) (horizontalCyclicSecond i)/ρ y)=_
    field_simp
  unfold horizontalDensitizedDivergence
  simp_rw [(he _).fderiv_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (fderiv ℝ (fun y => spatialWrittenCurl α y 1 2) x (horizontalSpatialAxis 0) +
    (fderiv ℝ (fun y => spatialWrittenCurl α y 2 0) x (horizontalSpatialAxis 1) +
    fderiv ℝ (fun y => spatialWrittenCurl α y 0 1) x (horizontalSpatialAxis 2)))/ρ x=0
  rw [←add_assoc,actualSpatialCovector_curl_closed α x hA,zero_div]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualSpatialCovector_curl_closed
#print axioms EMClassification.Tod4.actualHorizontalCurvature_density_divergence_zero