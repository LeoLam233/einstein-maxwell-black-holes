import TOD4_SELECTED_END_BOTH_POTENTIALS
import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2

/-! The actual far-end derivative of either global potential is the
original cut pullback of the same anchored field contraction; no
replacement far coordinate or duality orientation is introduced. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def originalTailMaxwellContraction
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M) (x : SpaceModel) :
    SpaceModel →L[ℝ] ℝ :=
  (B (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x))).comp (mfderiv CutModel STModel H.selectedEnd.ι x)

theorem actualOriginalTailPrimitive_hasFDerivAt
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M) (f : M → ℝ)
    (hf : ∀ y ∈ H.outside, HasMFDerivAt STModel RModel f y (B y (H.T y)))
    (x : SpaceModel) (hx : H.R < ‖x‖) :
    HasFDerivAt (f ∘ H.selectedEnd.ι) (originalTailMaxwellContraction H B x) x := by
  let U : Set SpaceModel := {y | H.selectedEnd.R₀ < ‖y‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hxU : x ∈ U := H.beyond_original_radius.trans hx
  have hI : ContMDiffAt CutModel STModel ∞ H.selectedEnd.ι x :=
    H.selectedEnd.smooth.contMDiffAt (hU.mem_nhds hxU)
  let q : H.FarLabel := ⟨x,hx⟩
  have hOut : H.selectedEnd.ι x ∈ H.outside := by
    have h := H.actualTailCut_val q
    rw [←h]
    exact (H.actualTailCut q).val.property
  exact ((hf _ hOut).comp x (hI.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt

theorem originalPrimitive_shift_const
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M) (f : M → ℝ)
    (hf : ∀ y ∈ H.outside, HasMFDerivAt STModel RModel f y (B y (H.T y)))
    (hS : ∀ y ∈ H.outside, ∀ t : ℝ, f (H.flow.eval t y) = f y) (l : ℝ) :
    (∀ y ∈ H.outside, HasMFDerivAt STModel RModel (fun z => f z-l) y (B y (H.T y))) ∧
      ∀ y ∈ H.outside, ∀ t : ℝ, f (H.flow.eval t y)-l = f y-l := by
  constructor
  · intro y hy
    have h := (hf y hy).sub (hasMFDerivAt_const (I:=STModel) (I':=RModel) (c:=l) (x:=y))
    let A : TVec y →L[ℝ] ℝ := B y (H.T y)
    have heq : A-(0 : TVec y →L[ℝ] ℝ) = A := sub_zero A
    change HasMFDerivAt STModel RModel (fun z => f z-l) y
      (A-(0 : TVec y →L[ℝ] ℝ)) at h
    rwa [heq] at h
  · intro y hy t
    rw [hS y hy t]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalTailPrimitive_hasFDerivAt
#print axioms EMClassification.Tod4.originalPrimitive_shift_const
