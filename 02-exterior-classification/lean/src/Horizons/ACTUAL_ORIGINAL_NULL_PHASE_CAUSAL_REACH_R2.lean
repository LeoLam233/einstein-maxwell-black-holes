import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS
import TOD6_HORIZON_GENERATOR_ACTUAL_STRICT_JET_REPARAM_GERM_R2
import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The velocity in the actual manifold, not its chart label alone,
is exactly the second component of the normalized phase. -/
theorem ClassificationInput.original_normalized_null_actual_velocity
    (H : ClassificationInput (M:=M) (S:=S))
    (O : (x : M) → TVec x) (c : ℝ → M × SpaceTimeModel) (t : ℝ)
    (hc : H.OriginalNormalizedNullAt O c t) :
    MDifferentiableAt RModel STModel (Prod.fst ∘ c) t ∧
      velocity (Prod.fst ∘ c) t = (c t).2 := by
  let x := Prod.fst ∘ c
  let p := x t
  let e := extChartAt STModel p
  have hp : x t ∈ e.source := mem_extChartAt_source p
  have hd := hc.2 p hp
  have hF : HasDerivAt (e ∘ x) (chartForward p (x t) (c t).2) t := by
    have hD := (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t hd
    exact hD
  have hxEq : x =ᶠ[𝓝 t] (e.symm ∘ e ∘ x) := by
    filter_upwards [hc.1.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with s hs
    exact (e.left_inv hs).symm
  obtain ⟨hdx,hv⟩ := ClassificationInput.inverseChart_velocity p hF (e.map_source hp)
  refine ⟨hdx.congr_of_eventuallyEq hxEq,?_⟩
  have heV := congrArg (fun L : ℝ →L[ℝ] SpaceTimeModel => L 1) (hxEq.mfderiv_eq (I:=RModel) (I':=STModel))
  exact heV.trans (hv.trans (chartBackward_forward p (x t) hp (c t).2))

/-- A future phase orbit really gives causal reach in the original
spacetime, on every nonnegative time interval. -/
theorem ClassificationInput.original_normalized_null_phase_causal_reach
    (H : ClassificationInput (M:=M) (S:=S))
    (O : (x : M) → TVec x) (c : ℝ → M × SpaceTimeModel)
    (hc : ∀ t, H.OriginalNormalizedNullAt O c t)
    (hCone : ∀ t, FutureCausal H.g H.timeDirection (c t).1 (c t).2)
    (a b : ℝ) (hab : a ≤ b) :
    CausalReach H.g H.timeDirection (c a).1 (c b).1 := by
  rcases hab.eq_or_lt with h|h
  · rw [h]; exact Relation.ReflTransGen.refl
  let x := Prod.fst ∘ c
  let ψ := fun t : ℝ => a+(b-a)*t
  have hψ (t : ℝ) : HasDerivAt ψ (b-a) t := by
    simpa only [ψ,id_eq,mul_one] using ((hasDerivAt_id t).const_mul (b-a)).const_add a
  have hxc : Continuous x := continuous_iff_continuousAt.mpr (fun t => (hc t).1)
  apply Relation.ReflTransGen.single
  refine ⟨x ∘ ψ,by simp [ψ,x],by simp [ψ,x],(hxc.comp (continuous_iff_continuousAt.mpr
    (fun t => (hψ t).continuousAt))).continuousOn,?_⟩
  intro t ht
  obtain ⟨hd,hv⟩ := H.original_normalized_null_actual_velocity O c (ψ t) (hc (ψ t))
  have hdψ : MDifferentiableAt RModel RModel ψ t :=
    mdifferentiableAt_iff_differentiableAt.mpr (hψ t).differentiableAt
  refine ⟨hd.comp t hdψ,?_⟩
  have hCone' : FutureCausal H.g H.timeDirection (x (ψ t)) (velocity x (ψ t)) := by
    rw [hv]
    exact hCone (ψ t)
  rw [horizon_actual_velocity_reparametrization x ψ t (b-a) hd (hψ t)]
  rcases hCone' with ⟨hgg,hT⟩
  exact ⟨by simpa only [comp_apply,map_smul,smul_apply,smul_eq_mul,mul_assoc] using
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hgg),
    by simpa only [comp_apply,map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg (sub_pos.mpr h) hT⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_normalized_null_actual_velocity
#print axioms EMClassification.ClassificationInput.original_normalized_null_phase_causal_reach
