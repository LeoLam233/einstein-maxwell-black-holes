import TOD6_HORIZON_GENERATOR_ACTUAL_PIECEWISE_STRICT_PATH_JOIN_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_WRITTEN_REGULAR_INVERSE
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

namespace ClassificationInput.OriginalPiecewiseStrictPath
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : H.outside}

theorem written_future_timelike_jet
    (P : H.OriginalPiecewiseStrictPath p q) (j : M) (t : ℝ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hJ : t ∉ P.joints)
    (hSrc : P.c t ∈ (extChartAt STModel j).source) :
    ∃ w, HasDerivAt ((extChartAt STModel j) ∘ P.c) w t ∧
      ChartTimelike (coordTensor H.g j) (writtenTime H.timeDirection j)
        (extChartAt STModel j (P.c t)) w := by
  obtain ⟨hD,hC⟩ := P.strict_jet t ht hJ
  let e := extChartAt STModel j
  let w := mfderiv STModel STModel e (P.c t) (velocity P.c t)
  obtain ⟨hw,hw'⟩ := chronologyActualForwardChartJet P.c j t hD hSrc
  have inherit {x₁ x₂ : M} (he : x₁=x₂) (w₁ : TVec x₁) (w₂ : TVec x₂)
      (hh : HEq w₁ w₂) (h : FutureTimelike H.g H.timeDirection x₂ w₂) :
      FutureTimelike H.g H.timeDirection x₁ w₁ := by
    subst x₂
    cases hh
    exact h
  exact ⟨w,hw,(chartTimelike_iff H.g H.timeDirection j _ (e.map_source hSrc) w).mpr
    (inherit (e.left_inv hSrc) _ _ hw' hC)⟩

/-- The actual continuous lift of a true original timelike piece has
its authentic derivative off the original finite set of joins. -/
theorem regular_lift_future_timelike_jet
    (P : H.OriginalPiecewiseStrictPath p q) (Ψ : E → M) (ℓ : ℝ → E)
    (j : M) (a t : ℝ) (ha : a ≤ 1) (ht : t ∈ Ioo (0:ℝ) a) (hJ : t ∉ P.joints)
    (hSrc : P.c t ∈ (extChartAt STModel j).source)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ SpaceTimeModel)
    (hD : ContDiffAt ℝ (1+1) ((extChartAt STModel j) ∘ Ψ) (ℓ t))
    (hInj : Injective (fderiv ℝ ((extChartAt STModel j) ∘ Ψ) (ℓ t)))
    (hℓ : ContinuousOn ℓ (Ico (0:ℝ) a))
    (hEq : EqOn (Ψ ∘ ℓ) P.c (Ico (0:ℝ) a)) :
    ∃ v, HasDerivAt ℓ v t ∧
      ChartTimelike (coordTensor H.g j) (writtenTime H.timeDirection j)
        (extChartAt STModel j (Ψ (ℓ t)))
        (fderiv ℝ ((extChartAt STModel j) ∘ Ψ) (ℓ t) v) := by
  let e := extChartAt STModel j
  obtain ⟨w,hw,hC⟩ := P.written_future_timelike_jet j t ⟨ht.1,ht.2.trans_le ha⟩ hJ hSrc
  have hEq' : EqOn ((e ∘ Ψ) ∘ ℓ) (e ∘ P.c) (Ico (0:ℝ) a) :=
    fun s hs => congrArg e (hEq hs)
  obtain ⟨v,hv,hv'⟩ := horizon_tube_written_interior_lift_derivative
    (e ∘ Ψ) ℓ (e ∘ P.c) a t w hDim ht hD hInj hℓ hEq' hw
  refine ⟨v,hv,?_⟩
  rw [hv',show Ψ (ℓ t) = P.c t from hEq ⟨ht.1.le,ht.2⟩]
  exact hC

end ClassificationInput.OriginalPiecewiseStrictPath
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalPiecewiseStrictPath.written_future_timelike_jet
#print axioms EMClassification.ClassificationInput.OriginalPiecewiseStrictPath.regular_lift_future_timelike_jet
