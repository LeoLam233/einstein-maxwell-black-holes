import INPUT_FOUNDATION

open Set
open scoped Manifold BigOperators Matrix
namespace EMClassification

theorem eAxis_eq_orthonormalBasis (i : Ix4) :
    eAxis i = EuclideanSpace.basisFun Ix4 ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  ext j
  exact (show (EuclideanSpace.single i (1 : ℝ)) j = (if j=i then 1 else 0) from
    PiLp.single_apply (p:=2) (ι:=Ix4) (𝕜:=ℝ) i 1 j).symm

theorem sum_smul_eAxis (v : SpaceTimeModel) : (∑ i : Ix4, v i • eAxis i) = v := by
  simpa only [EuclideanSpace.basisFun_repr,eAxis_eq_orthonormalBasis] using
    (EuclideanSpace.basisFun Ix4 ℝ).sum_repr v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem coordTensor_at_chartCenter (B : MetricField M) (p : M) (i j : Ix4) :
    coordTensor B p (extChartAt STModel p p) i j = B p (eAxis i) (eAxis j) := by
  let e := extChartAt STModel p
  have h := mfderivWithin_range_extChartAt_symm (I := STModel) (x := p)
  rw [show Set.range STModel = Set.univ from by simp [STModel], mfderivWithin_univ] at h
  have axis (k : Ix4) : mfderiv STModel STModel e.symm (e p) (eAxis k) = eAxis k :=
    congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel => L (eAxis k)) h
  change B (e.symm (e p)) (mfderiv STModel STModel e.symm (e p) (eAxis i))
    (mfderiv STModel STModel e.symm (e p) (eAxis j)) = _
  calc
    _ = B (e.symm (e p)) (eAxis i) (eAxis j) :=
      congrArg₂ (fun u v : SpaceTimeModel => B (e.symm (e p)) u v) (axis i) (axis j)
    _ = _ := congrArg (fun x : M => B x (eAxis i) (eAxis j))
      (e.left_inv (mem_extChartAt_source p))

theorem chartCenter_tensor_row (B : MetricField M) (p : M) (i : Ix4) (v : SpaceTimeModel) :
    (coordTensor B p (extChartAt STModel p p) *ᵥ fun j => v j) i = B p (eAxis i) v := by
  let L : SpaceTimeModel →L[ℝ] ℝ := B p (eAxis i)
  calc
    _ = ∑ j : Ix4, L (eAxis j) * v j := by
      change (∑ j : Ix4, coordTensor B p (extChartAt STModel p p) i j * v j) = _
      exact Finset.sum_congr rfl (fun j _ =>
        congrArg (fun a : ℝ => a * v j) (coordTensor_at_chartCenter B p i j))
    _ = L (∑ j : Ix4, v j • eAxis j) := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg L (sum_smul_eAxis v)

theorem chartCenter_tensor_pair (B : MetricField M) (p : M) (u v : SpaceTimeModel) :
    (fun i => u i) ⬝ᵥ (coordTensor B p (extChartAt STModel p p) *ᵥ fun j => v j) = B p u v := by
  let L : SpaceTimeModel →L[ℝ] ℝ := (B p).flip v
  calc
    _ = ∑ i : Ix4, u i * B p (eAxis i) v := by
      simp only [dotProduct,chartCenter_tensor_row]
    _ = L (∑ i : Ix4, u i • eAxis i) := by
      change ∑ i : Ix4, u i * L (eAxis i) = L (∑ i : Ix4, u i • eAxis i)
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := congrArg L (sum_smul_eAxis u)

end EMClassification

#print axioms EMClassification.sum_smul_eAxis
#print axioms EMClassification.coordTensor_at_chartCenter
#print axioms EMClassification.chartCenter_tensor_pair
