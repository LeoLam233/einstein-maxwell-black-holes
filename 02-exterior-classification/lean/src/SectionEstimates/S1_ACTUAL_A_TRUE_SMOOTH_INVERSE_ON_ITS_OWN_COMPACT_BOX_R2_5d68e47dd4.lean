import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTH_NATIVE_PRODUCT_PAYS_ITS_OWN_METRIC_LIPSCHITZ_PRICE_AND_LITERAL_UNIT_CONE_R10
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace EMClassification.Tod4
open Set Function Filter Topology Metric
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 5500000 in
/-- A real physical product chart with its real smooth inverse
pays a uniformly positive bound for its whole derivative on
a compact buffer. The unit test is performed in the norm of
the same receiving product, not the norm of a substitute
overlap chart. -/
theorem actualS1_a_true_native_product_with_its_own_smooth_inverse_pays_one_positive_lower_derivative_price_on_its_compact_buffer
    (F : OpenPartialHomeomorph ActualS1NativeProductModel SpaceTimeModel)
    (O K : Set ActualS1NativeProductModel) (OO : IsOpen O)
    (KC : IsCompact K) (KO : K⊆O) (OS : O⊆F.source)
    (FS : ContDiffOn ℝ ∞ F O)
    (Inv : ∀ q∈K,ContDiffAt ℝ ∞ F.symm (F q)) :
    ∃ b>0,∀ q∈K,∀ v : ActualS1NativeProductModel,b*‖v‖≤‖fderiv ℝ F q v‖ := by
  let T := K×ˢsphere (0:ActualS1NativeProductModel) 1
  let J := fderiv ℝ F
  let f (q : ActualS1NativeProductModel×ActualS1NativeProductModel) := ‖J q.1 q.2‖
  have TC : IsCompact T := KC.prod (isCompact_sphere _ _)
  have D : ContinuousOn J K := (FS.continuousOn_fderiv_of_isOpen OO (by simp)).mono KO
  have fC : ContinuousOn f T :=
    ((D.comp continuous_fst.continuousOn (fun _ Q=>Q.1)).clm_apply continuous_snd.continuousOn).norm
  have f₀ (q : ActualS1NativeProductModel×ActualS1NativeProductModel) (Q : q∈T) : 0<f q := by
    have fI := actualS1_a_true_local_smooth_inverse_gives_injection_for_the_entire_metric_chart_derivative
      F q.1 (OS (KO Q.1)) (FS.contDiffAt (OO.mem_nhds (KO Q.1))) (Inv q.1 Q.1)
    apply norm_pos_iff.mpr
    intro E
    have q0 : q.2=0 := fI (E.trans (map_zero _).symm)
    have one := mem_sphere_zero_iff_norm.mp Q.2
    simp only [q0,norm_zero] at one
    exact zero_ne_one one
  obtain ⟨b,b₀,lb⟩ := TC.exists_forall_le' fC f₀
  refine ⟨b,b₀,?_⟩
  intro q Q v
  by_cases X : v=0
  · simp [X]
  let ν := ‖v‖
  have ν₀ : 0<ν := norm_pos_iff.mpr X
  let u := ν⁻¹ • v
  have one : ‖u‖=1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ν₀),inv_mul_cancel₀ ν₀.ne']
  have E : (q,u)∈T := ⟨Q,mem_sphere_zero_iff_norm.mpr one⟩
  have h := lb (q,u) E
  change b≤‖J q u‖ at h
  rw [show u=ν⁻¹ • v from rfl,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ν₀),
    ←div_eq_inv_mul] at h
  exact (le_div_iff₀ ν₀).mp h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_a_true_native_product_with_its_own_smooth_inverse_pays_one_positive_lower_derivative_price_on_its_compact_buffer
