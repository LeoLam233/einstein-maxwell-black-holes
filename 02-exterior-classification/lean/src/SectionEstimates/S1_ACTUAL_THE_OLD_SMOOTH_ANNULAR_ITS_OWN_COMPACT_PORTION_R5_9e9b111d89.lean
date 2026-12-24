import TOD4_TOD5_S1_ACTUAL_EVERY_TRUE_CLOSED_NATIVE_CONTACT_IS_A_LIMIT_OF_GENUINE_COPIED_DOC_POINTS_IN_ITS_SAME_ROOM_R4
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTH_NATIVE_PRODUCT_PAYS_ITS_OWN_METRIC_LIPSCHITZ_PRICE_AND_LITERAL_UNIT_CONE_R10

namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap
open scoped Manifold Topology ContDiff
noncomputable section

set_option maxHeartbeats 7800000 in
/-- The original strictly spacelike annulus gives a *uniform*
unmoved conormal price on its own compact physical section.
Take the minimum over its actual closed family of native
unit causal vectors. A projection to another graph, or a
second timelike metric in the cutoff region, is unnecessary. -/
theorem actualS1_the_true_smooth_contact_on_one_compact_original_annular_room_pays_its_unmoved_full_conormal_margin
    (K : Set SpaceModel) (KC : IsCompact K) (u : SpaceModel→ℝ)
    (uC : ContinuousOn u K) (duC : ContinuousOn (fderiv ℝ u) K)
    (B : Set ActualS1NativeProductModel)
    (g : ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (gC : ContinuousOn g B) (KG : ∀ x∈K,(u x,x)∈B)
    (κ : ℝ) (κ₀ : 0<κ)
    (cross : ∀ q∈B,∀ v : ActualS1NativeProductModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→g q v (1,0)≤ -2*κ)
    (positive : ∀ x∈K,∀ v : ActualS1NativeProductModel,g (u x,x) v v≤0→
      g (u x,x) v (1,0)<0→0<v.1-fderiv ℝ u x v.2) :
    ∃ m>0,∀ x∈K,∀ v : ActualS1NativeProductModel,g (u x,x) v v≤0→
      g (u x,x) v (1,0)<0→m*‖v‖≤v.1-fderiv ℝ u x v.2 := by
  let E := ActualS1NativeProductModel
  let S := sphere (0:E) 1
  let D := K×ˢS
  have DC : IsCompact D := KC.prod (isCompact_sphere _ _)
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp DC
  let z (q : D) : E := (u q.val.1,q.val.1)
  let v (q : D) : E := q.val.2
  let s (q : D) := g (z q) (v q) (v q)
  let p (q : D) := g (z q) (v q) (1,0)
  let f (q : D) := (v q).1-fderiv ℝ u q.val.1 (v q).2
  have xC : Continuous (fun q : D=>q.val.1) := continuous_fst.comp continuous_subtype_val
  have vC : Continuous v := continuous_snd.comp continuous_subtype_val
  have zC : Continuous z := (uC.comp_continuous xC (fun q=>q.property.1)).prodMk xC
  have hC : Continuous (g∘z) := gC.comp_continuous zC (fun q=>KG q.val.1 q.property.1)
  have H : Continuous (fun q : D=>g (z q) (v q)) := hC.clm_apply vC
  have sC : Continuous s := H.clm_apply vC
  have pC : Continuous p := H.clm_apply continuous_const
  have lC : Continuous (fun q : D=>fderiv ℝ u q.val.1) :=
    duC.comp_continuous xC (fun q=>q.property.1)
  have fC : Continuous f := (continuous_fst.comp vC).sub (lC.clm_apply (continuous_snd.comp vC))
  let B' : Set D := {q|s q≤0∧p q≤0}
  have compact : IsCompact B' := ((isClosed_le sC continuous_const).inter (isClosed_le pC continuous_const)).isCompact
  have unit : ∃ m>0,∀ q∈B',m≤f q := by
    by_cases N : B'.Nonempty
    · obtain ⟨q,Q,minq⟩ := compact.exists_isMinOn N fC.continuousOn
      have vN : ‖v q‖=1 := by simpa only [S,mem_sphere,dist_zero_right] using q.property.2
      have sign : p q<0 := (cross (z q) (KG q.val.1 q.property.1) (v q) vN Q.1 Q.2).trans_lt
        (by linarith only [κ₀])
      exact ⟨f q,positive q.val.1 q.property.1 (v q) Q.1 sign,minq⟩
    · exact ⟨1,zero_lt_one,fun q Q=>(N ⟨q,Q⟩).elim⟩
  obtain ⟨m,m₀,pay⟩ := unit
  refine ⟨m,m₀,?_⟩
  intro x X
  let l : E→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ SpaceModel-
    (fderiv ℝ u x).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have line : ∀ v : E,‖v‖=1→g (u x,x) v v≤0→g (u x,x) v (1,0)≤0→m≤l v := by
    intro v V VQ VP
    let q : D := ⟨(x,v),X,by simpa only [S,mem_sphere,dist_zero_right] using V⟩
    exact pay q ⟨VQ,VP⟩
  intro v V F
  let G := g (u x,x)
  have v₀ : v≠0 := by
    intro E
    subst v
    simp only [map_zero,zero_apply,lt_self_iff_false] at F
  let r := ‖v‖
  have r₀ : 0<r := norm_pos_iff.mpr v₀
  let v' := r⁻¹ • v
  have v₁ : ‖v'‖=1 := by
    dsimp only [v']
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r₀),inv_mul_cancel₀ r₀.ne']
  have vC' : G v' v'≤0 := by
    simp only [v',map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le) V)
  have vF' : G v' (1,0)≤0 := by
    simp only [v',map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le) F.le
  have cost := line v' v₁ vC' vF'
  rw [show l v'=r⁻¹*l v by simp only [v',map_smul,smul_eq_mul],←div_eq_inv_mul] at cost
  exact (le_div_iff₀ r₀).mp cost

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_smooth_contact_on_one_compact_original_annular_room_pays_its_unmoved_full_conormal_margin
