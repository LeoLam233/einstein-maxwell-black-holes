import DOC_ACTUAL_CHART_CENTER_TENSOR_R3
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open Set
open Matrix
open scoped Manifold ContDiff BigOperators
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

def endUnitAxis (i : Ix3) : SpaceModel :=
  WithLp.toLp 2 (fun j => if i=j then 1 else 0)

theorem endUnitAxis_basis (i : Ix3) :
    endUnitAxis i = EuclideanSpace.basisFun Ix3 ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  ext j
  change (if i=j then (1 : ℝ) else 0) = (EuclideanSpace.single i (1 : ℝ)) j
  rw [show (EuclideanSpace.single i (1 : ℝ)) j = (if j=i then 1 else 0) from
    PiLp.single_apply (p:=2) (ι:=Ix3) (𝕜:=ℝ) i 1 j]
  simp only [eq_comm]

theorem sum_smul_endUnitAxis (v : SpaceModel) : (∑ i : Ix3, v i • endUnitAxis i) = v := by
  simpa only [EuclideanSpace.basisFun_repr,endUnitAxis_basis] using
    (EuclideanSpace.basisFun Ix3 ℝ).sum_repr v

theorem end_written_axis_read (ι : SpaceModel → M) (x : SpaceModel)
    (smooth : ContMDiffAt CutModel STModel ∞ ι x) (i : Ix3) :
    embeddingVelocity ((extChartAt STModel (ι x)) ∘ ι) x i =
      mfderiv CutModel STModel ι x (endUnitAxis i) := by
  let e := extChartAt STModel (ι x)
  have hcenter : ι x ∈ (extChartAt STModel (ι x)).source := mem_extChartAt_source (ι x)
  have hsrc : ι x ∈ (chartAt SpaceTimeModel (ι x)).source := by
    simpa only [extChartAt_source] using hcenter
  have he := mdifferentiableAt_extChartAt (I:=STModel) (x:=ι x) hsrc
  have h := mfderiv_comp_apply x he (smooth.mdifferentiableAt (by simp)) (endUnitAxis i)
  have hE := mfderiv_extChartAt_self (I:=STModel) (x:=ι x)
  have axis (v : SpaceTimeModel) : mfderiv STModel STModel e (ι x) v = v :=
    congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel => L v) hE
  have tr : mfderiv CutModel STModel (e ∘ ι) x (endUnitAxis i) =
      mfderiv CutModel STModel ι x (endUnitAxis i) := h.trans (axis _)
  rw [mfderiv_eq_fderiv] at tr
  exact tr

theorem endH_is_actual_pair (g : MetricField M) (ι : SpaceModel → M) (x : SpaceModel)
    (smooth : ContMDiffAt CutModel STModel ∞ ι x) (i j : Ix3) :
    endH g ι x i j = g (ι x) (mfderiv CutModel STModel ι x (endUnitAxis i))
      (mfderiv CutModel STModel ι x (endUnitAxis j)) := by
  let P : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel ι x
  let u : SpaceTimeModel := P (endUnitAxis i)
  let v : SpaceTimeModel := P (endUnitAxis j)
  unfold endH inducedCoord
  simp only [Function.comp_apply,end_written_axis_read ι x smooth]
  change (∑ a : Ix4, ∑ b : Ix4, coordTensor g (ι x) (extChartAt STModel (ι x) (ι x)) a b *
    u a * v b) = g (ι x) u v
  rw [← chartCenter_tensor_pair]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem endH_quadratic_is_actual (g : MetricField M) (ι : SpaceModel → M) (x : SpaceModel)
    (smooth : ContMDiffAt CutModel STModel ∞ ι x) (v : SpaceModel) :
    (∑ i : Ix3, ∑ j : Ix3, endH g ι x i j * v i * v j) =
      g (ι x) (mfderiv CutModel STModel ι x v) (mfderiv CutModel STModel ι x v) := by
  let P : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel ι x
  let B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ := g (ι x)
  let A (i : Ix3) : SpaceTimeModel := P (endUnitAxis i)
  let y : SpaceTimeModel := ∑ i : Ix3, v i • A i
  have terms : P v = y := by
    simpa only [map_sum,map_smul,y,A] using (congrArg P (sum_smul_endUnitAxis v)).symm
  have row (i : Ix3) : B (A i) y = ∑ j : Ix3, v j * B (A i) (A j) := by
    change B (A i) (∑ j : Ix3, v j • A j) = _
    simp only [map_sum,map_smul,smul_eq_mul]
  have pair : B y y = ∑ i : Ix3, v i * B (A i) y := by
    let L : SpaceTimeModel →L[ℝ] ℝ := B.flip y
    change L (∑ i : Ix3, v i • A i) = ∑ i : Ix3, v i * L (A i)
    simp only [map_sum,map_smul,smul_eq_mul]
  change _ = B (P v) (P v)
  rw [terms,pair]
  apply Finset.sum_congr rfl
  intro i _
  rw [row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [endH_is_actual_pair g ι x smooth]
  change B (A i) (A j) * v i * v j = v i * (v j * B (A i) (A j))
  ring

end EMClassification

#print axioms EMClassification.end_written_axis_read
#print axioms EMClassification.endH_is_actual_pair
#print axioms EMClassification.endH_quadratic_is_actual
