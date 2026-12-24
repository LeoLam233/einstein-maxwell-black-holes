import TOD6_HORIZON_ACTUAL_AUX_NULL_PHASE_COMPACT

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Compact physical chart phases require continuous coefficients
only on the compact actual coordinate buffer. Outside that buffer
the total functions used to write the chart are irrelevant. -/
theorem horizon_original_auxiliary_null_phase_compact_on_buffer
    {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel → SpaceTimeModel}
    (C : ChartCone G O V) (K : Set SpaceTimeModel) (hK : IsCompact K) (hKO : K ⊆ O)
    (hB : ContinuousOn (chartB G) K) (hV : ContinuousOn V K)
    (A : SpaceTimeModel → ChartBilinear) (hA : ContinuousOn A K)
    (hApos : ∀ x ∈ K, ∀ u : SpaceTimeModel, u ≠ 0 → 0 < A x u u) :
    let phase : Set GeodesicState := {q | q.1 ∈ K ∧ A q.1 q.2 q.2 = 1 ∧
      chartB G q.1 q.2 q.2 = 0 ∧ chartB G q.1 q.2 (V q.1) ≤ 0}
    IsCompact phase ∧ ∀ q ∈ phase, ChartCausal G V q.1 q.2 := by
  dsimp only
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B : K → ChartBilinear := fun x => chartB G x.val
  let A' : K → ChartBilinear := fun x => A x.val
  let V' : K → SpaceTimeModel := fun x => V x.val
  have hA' : Continuous A' := continuousOn_iff_continuous_domRestrict.mp hA
  have hB' : Continuous B := continuousOn_iff_continuous_domRestrict.mp hB
  have hV' : Continuous V' := continuousOn_iff_continuous_domRestrict.mp hV
  have hAa : Continuous (fun q : K × SpaceTimeModel => A' q.1 q.2 q.2) :=
    (((hA'.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hGb : Continuous (fun q : K × SpaceTimeModel => B q.1 q.2 q.2) :=
    (((hB'.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hGt : Continuous (fun q : K × SpaceTimeModel => B q.1 q.2 (V' q.1)) :=
    (((hB'.comp continuous_fst).clm_apply continuous_snd).clm_apply (hV'.comp continuous_fst))
  obtain ⟨c,hc,hLo⟩ := horizon_generator_uniform_screen_lower (univ : Set K) isCompact_univ
    A' (fun _ => 0) (fun _ => 0) continuous_const continuous_const hAa
    (fun _ _ _ => by simp) (fun x _ u _ _ hu => hApos x.val x.property u hu)
  let R := Real.sqrt (1/c)
  let F : Set (K × SpaceTimeModel) := {q | A' q.1 q.2 q.2 = 1 ∧ B q.1 q.2 q.2 = 0 ∧
    B q.1 q.2 (V' q.1) ≤ 0}
  have hF : IsClosed F := (isClosed_eq hAa continuous_const).inter
    ((isClosed_eq hGb continuous_const).inter (isClosed_le hGt continuous_const))
  have hS : F ⊆ univ ×ˢ closedBall (0:SpaceTimeModel) R := by
    intro q hq
    refine ⟨mem_univ _,?_⟩
    rw [mem_closedBall,dist_zero_right]
    have hn := hLo q.1 (mem_univ _) q.2 rfl rfl
    change A' q.1 q.2 q.2 = 1 ∧ _ at hq
    rw [hq.1] at hn
    have hS : ‖q.2‖^2 ≤ 1/c := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hn)
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1/c),norm_nonneg q.2,Real.sqrt_nonneg (1/c)]
  have hComp : IsCompact F := by
    have h := (isCompact_univ.prod (isCompact_closedBall (0:SpaceTimeModel) R)).inter_right hF
    rwa [inter_eq_right.mpr hS] at h
  let π : K × SpaceTimeModel → GeodesicState :=
    fun p => (p.1.val,p.2)
  have hπ : Continuous π := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hEq : π '' F = {q | q.1 ∈ K ∧ A q.1 q.2 q.2 = 1 ∧ chartB G q.1 q.2 q.2 = 0 ∧
      chartB G q.1 q.2 (V q.1) ≤ 0} := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.1.property,hx⟩
    · intro hq
      exact ⟨(⟨q.1,hq.1⟩,q.2),hq.2,rfl⟩
  refine ⟨hEq ▸ hComp.image hπ,?_⟩
  intro q hq
  have hn : q.2 ≠ 0 := by
    intro h
    have he := hq.2.1
    rw [h,map_zero] at he
    norm_num at he
  exact ⟨hq.2.2.1.le,lt_of_le_of_ne hq.2.2.2
    (C.pair_ne_zero (hKO hq.1) hn hq.2.2.1.le (C.time _ (hKO hq.1)))⟩

end
end EMClassification
#print axioms EMClassification.horizon_original_auxiliary_null_phase_compact_on_buffer