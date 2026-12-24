import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem horizon_generator_linear_transport_unique
    {a b : ℝ} (A : ℝ → E →L[ℝ] E) (F K : ℝ → E)
    (hA : ContinuousOn A (Icc a b))
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (A t (F t)) t)
    (hK : ∀ t ∈ Icc a b, HasDerivAt K (A t (K t)) t)
    (h0 : F a = K a) :
    EqOn F K (Icc a b) := by
  classical
  by_cases hab : a ≤ b
  swap
  · intro t ht
    exact (hab (ht.1.trans ht.2)).elim
  obtain ⟨t₀,ht₀,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a,left_mem_Icc.mpr hab⟩ hA.norm
  let L : NNReal := ⟨‖A t₀‖,norm_nonneg _⟩
  have hLip (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith L (A t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((A t).le_opNorm (u-v)).trans
      (mul_le_mul_of_nonneg_right (hmax ht) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun t u => A t u) (s:=fun _ => univ)
    (fun t ht => (hLip t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp)
    (fun t ht => (hK t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hK t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) h0

end
end EMClassification
#print axioms EMClassification.horizon_generator_linear_transport_unique
