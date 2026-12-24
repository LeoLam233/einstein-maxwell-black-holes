import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original transverse null ray is past-directed solely from
the true normalization g(k,N)=1 with a future-null k. No auxiliary
orthonormalization or choice of time coordinates is needed. -/
theorem ClassificationInput.original_null_transverse_positive_time_pair
    (H : ClassificationInput (M:=M) (S:=S)) (x : M) (k N : TVec x)
    (hk : H.g x k k = 0) (hkT : H.g x k (H.timeDirection x) < 0)
    (hN : H.g x N N = 0) (hPair : H.g x k N = 1) :
    0 < H.g x N (H.timeDirection x) := by
  let B := H.g x
  let T := H.timeDirection x
  let w := T - B k T • N
  have hk0 : k ≠ 0 := by intro h; simp [h] at hkT
  have hw : B k w = 0 := by
    unfold w
    rw [map_sub,map_smul,smul_eq_mul,hPair,mul_one,sub_self]
  have hw0 := actualLorentz_nullPerp_nonnegative H.g H.lorentz x k w hk0 hk hw
  have hExp : B w w = B T T - 2*(B k T)*(B N T) := by
    unfold w
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
    rw [show B T N = B N T from actualMetric_symmetry H.g H.lorentz x T N,
      show B N N = 0 from hN]
    ring
  rw [hExp] at hw0
  by_contra! h
  have hnon := mul_nonneg_of_nonpos_of_nonpos hkT.le h
  have hT := H.timelike_direction x
  change B T T < 0 at hT
  change B k T < 0 at hkT
  change B N T ≤ 0 at h
  change 0 ≤ B k T * B N T at hnon
  linarith

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_null_transverse_positive_time_pair