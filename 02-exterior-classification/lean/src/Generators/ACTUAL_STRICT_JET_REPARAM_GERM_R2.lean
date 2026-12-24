import TOD6_HORIZON_GENERATOR_ORIGINAL_NORMALIZED_ACTUAL_ORBIT_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_STRICT_PATH_IN_DOC

open Set Filter Function
open scoped Manifold Topology
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem horizon_actual_timelike_positive_reparametrization_at
    (g : MetricField M) (T : (p : M) → TVec p) (c : ℝ → M)
    (ψ : ℝ → ℝ) (t k : ℝ)
    (hψ : HasDerivAt ψ k t) (hk : 0 < k)
    (hc : MDifferentiableAt RModel STModel c (ψ t))
    (hv : FutureTimelike g T (c (ψ t)) (velocity c (ψ t))) :
    MDifferentiableAt RModel STModel (c ∘ ψ) t ∧
      FutureTimelike g T ((c ∘ ψ) t) (velocity (c ∘ ψ) t) := by
  have hd : MDifferentiableAt RModel RModel ψ t :=
    mdifferentiableAt_iff_differentiableAt.mpr hψ.differentiableAt
  refine ⟨hc.comp t hd,?_⟩
  rw [horizon_actual_velocity_reparametrization c ψ t k hc hψ]
  rcases hv with ⟨hgg,ht⟩
  constructor
  · simpa only [comp_apply,map_smul,smul_apply,smul_eq_mul,mul_assoc] using
      mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg hk hgg)
  · simpa only [comp_apply,map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg hk ht

theorem horizon_actual_timelike_jet_congr_germ
    (g : MetricField M) (T : (p : M) → TVec p) (f c : ℝ → M) (t : ℝ)
    (he : f =ᶠ[𝓝 t] c)
    (hc : MDifferentiableAt RModel STModel c t ∧
      FutureTimelike g T (c t) (velocity c t)) :
    MDifferentiableAt RModel STModel f t ∧
      FutureTimelike g T (f t) (velocity f t) := by
  refine ⟨hc.1.congr_of_eventuallyEq he,?_⟩
  have hv : (show SpaceTimeModel from velocity f t) =
      (show SpaceTimeModel from velocity c t) :=
    congrArg (fun L : ℝ →L[ℝ] SpaceTimeModel => L 1) (he.mfderiv_eq (I:=RModel) (I':=STModel))
  change FutureTimelike g T (f t) (show SpaceTimeModel from velocity f t)
  rw [hv,he.self_of_nhds]
  exact hc.2

end EMClassification
#print axioms EMClassification.horizon_actual_timelike_positive_reparametrization_at
#print axioms EMClassification.horizon_actual_timelike_jet_congr_germ