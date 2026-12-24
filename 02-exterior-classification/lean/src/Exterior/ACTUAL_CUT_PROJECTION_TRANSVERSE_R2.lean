import DOC_ACTUAL_ORBIT_PROJECTION_KERNEL_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCutProjection_transverse
    (H : ClassificationInput (M:=M) (S:=S)) (x : S)
    (out : H.cut.inclusion x ∈ H.outside)
    (timelike : FutureTimelike H.g H.timeDirection (H.cut.inclusion x) (H.T (H.cut.inclusion x))) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ ψ : M → OrbitSpace H.flow H.outside,
      (∀ p : H.outside, ψ p.val = H.actualOrbitProjection p) ∧
      ContMDiffAt CutModel CutModel ∞ (ψ ∘ H.cut.inclusion) x ∧
      Function.Bijective (mfderiv CutModel CutModel (ψ ∘ H.cut.inclusion) x) := by
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  let p : H.outside := ⟨H.cut.inclusion x,out⟩
  obtain ⟨ψ,read,sm,kernel⟩ := H.actualAmbientOrbitRead_kernel p
  let j := H.cut.inclusion
  let L := mfderiv CutModel STModel j x
  let B := mfderiv CutModel CutModel (ψ ∘ j) x
  have hj : ContMDiffAt CutModel STModel ∞ j x := H.cut.smooth.contMDiffAt
  have sm' : ContMDiffAt STModel CutModel ∞ ψ (j x) := sm
  have form (v : TangentSpace CutModel x) :
      B v = mfderiv STModel CutModel ψ (j x) (L v) :=
    mfderiv_comp_apply x (sm'.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) v
  have hzero (v : TangentSpace CutModel x) (hv : B v = 0) : v = 0 := by
    have hz : mfderiv STModel CutModel ψ (j x) (L v) = 0 := (form v).symm.trans hv
    obtain ⟨s,hs⟩ := (kernel (L v)).mp hz
    by_contra hn
    have hp : 0 < H.g (j x) (L v) (L v) := H.cut.spacelike x v hn
    have hc : H.g (j x) (s • H.T (j x)) (s • H.T (j x)) =
        s^2 * H.g (j x) (H.T (j x)) (H.T (j x)) := by
      calc
        _ = (s • H.g (j x) (H.T (j x))) (s • H.T (j x)) :=
          congrArg (fun A : TVec (j x) →L[ℝ] ℝ => A (s • H.T (j x)))
            (map_smul (H.g (j x)) s (H.T (j x)))
        _ = s • (H.g (j x) (H.T (j x)) (s • H.T (j x))) := rfl
        _ = s • (s • H.g (j x) (H.T (j x)) (H.T (j x))) := by rw [map_smul]
        _ = _ := by simp only [smul_eq_mul]; ring
    have hnp : H.g (j x) (L v) (L v) ≤ 0 := by
      change L v = s • H.T (j x) at hs
      rw [hs,hc]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) timelike.1.le
    exact (not_lt_of_ge hnp) hp
  have hInj : Function.Injective B := by
    intro v w h
    have h' : B (v-w) = 0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (hzero (v-w) h')
  have hSur : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=B.toLinearMap) (by rfl)).mp hInj
  exact ⟨ψ,read,sm'.comp x hj,⟨hInj,hSur⟩⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCutProjection_transverse
