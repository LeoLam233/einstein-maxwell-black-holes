import TOD4_S1_ACTUAL_COMPACT_FINITE_CUTOFF_CHART_EMBEDDING_R4

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The same native finite observations define a closed embedding
on the physical compact piece. This makes diagonal limits actual
points of that piece rather than merely coordinate tuples. -/
theorem actualS1_same_compact_finite_native_observation_closed_embedding
    {M I : Type*} [TopologicalSpace M] (K : Set M) (Kc : IsCompact K)
    (O : I→Set M) (χ : I→M→ℝ) (chart : I→M→SpaceTimeModel)
    (χC : ∀ i,Continuous (χ i)) (chartC : ∀ i,ContinuousOn (chart i) (O i))
    (Oo : ∀ i,IsOpen (O i)) (supp : ∀ i,tsupport (χ i)⊆O i)
    (some : ∀ x∈K,∃ i,χ i x≠0) (inside : ∀ i x,χ i x≠0→x∈O i)
    (inj : ∀ i,InjOn (chart i) (O i)) :
    Topology.IsClosedEmbedding (fun x : K=>actualS1FiniteCutoffObservation χ chart x.val) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have C := actualS1_finite_same_physical_observation_continuous_within_support_charts χ chart O χC chartC Oo supp
  have J := actualS1_finite_same_cutoff_observation_is_injective_on_original_compact_piece K O χ chart some inside inj
  exact (C.comp continuous_subtype_val).isClosedEmbedding
    (fun a b E=>Subtype.ext (J a.property b.property E))

/-- At a genuine nonvanishing observation slot, recovery of the
original chart coordinate is locally Lipschitz in the actual
observation distance, with explicit inverse weight cost. -/
theorem actualS1_native_observation_nonzero_slot_recovers_chart_Lipschitz_price
    (a b : ℝ×SpaceTimeModel) (ε M : ℝ) (ε0 : 0<ε)
    (A : ε≤a.1) (B : ε≤b.1) (F : ‖b.2‖≤M) :
    ‖a.1⁻¹ • a.2-b.1⁻¹ • b.2‖≤(ε⁻¹+M/ε^2)*dist a b := by
  have a0 : 0<a.1 := ε0.trans_le A
  have b0 : 0<b.1 := ε0.trans_le B
  have ab : ε^2≤a.1*b.1 := by
    simpa only [pow_two] using mul_le_mul A B ε0.le a0.le
  have E : |a.1⁻¹-b.1⁻¹|≤|a.1-b.1|/ε^2 := by
    have e : a.1⁻¹-b.1⁻¹=(b.1-a.1)/(a.1*b.1) := by field_simp [a0.ne',b0.ne']
    rw [e,abs_div,abs_sub_comm,abs_of_pos (mul_pos a0 b0)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ε0) ab
  have D1 : |a.1-b.1|≤dist a b := by rw [Prod.dist_eq,←Real.dist_eq]; exact le_max_left _ _
  have D2 : ‖a.2-b.2‖≤dist a b := by rw [Prod.dist_eq,←dist_eq_norm]; exact le_max_right _ _
  calc
    ‖a.1⁻¹ • a.2-b.1⁻¹ • b.2‖ =
        ‖a.1⁻¹ • (a.2-b.2)+(a.1⁻¹-b.1⁻¹) • b.2‖ := by
      rw [smul_sub,sub_smul]; congr 1; abel
    _≤‖a.1⁻¹ • (a.2-b.2)‖+‖(a.1⁻¹-b.1⁻¹) • b.2‖ := norm_add_le _ _
    _≤ε⁻¹*dist a b+(dist a b/ε^2)*M := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a0)]
      exact add_le_add
        (mul_le_mul (inv_le_inv₀ a0 ε0 |>.mpr A) D2 (norm_nonneg _) (inv_nonneg.mpr ε0.le))
        (mul_le_mul (E.trans (div_le_div_of_nonneg_right D1 (sq_nonneg _))) F (norm_nonneg _)
          (div_nonneg dist_nonneg (sq_nonneg _)))
    _=_ := by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_compact_finite_native_observation_closed_embedding
#print axioms EMClassification.Tod4.actualS1_native_observation_nonzero_slot_recovers_chart_Lipschitz_price