import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_SCREEN_LOWER_R3
import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_FORM_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Compactness of the exact unit auxiliary null directions over a
compact physical base. The future inequality is written weakly in
the closed-set construction; the Lorentz cone upgrades it to strict. -/
theorem horizon_original_auxiliary_null_phase_compact
    {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel → SpaceTimeModel}
    (C : ChartCone G O V) (K : Set SpaceTimeModel) (hK : IsCompact K) (hKO : K ⊆ O)
    (hB : Continuous (chartB G)) (hV : Continuous V)
    (A : SpaceTimeModel → ChartBilinear) (hA : Continuous A)
    (hApos : ∀ x ∈ K, ∀ u : SpaceTimeModel, u ≠ 0 → 0 < A x u u) :
    let phase : Set GeodesicState := {q | q.1 ∈ K ∧ A q.1 q.2 q.2 = 1 ∧
      chartB G q.1 q.2 q.2 = 0 ∧ chartB G q.1 q.2 (V q.1) ≤ 0}
    IsCompact phase ∧ ∀ q ∈ phase, ChartCausal G V q.1 q.2 := by
  dsimp only
  let phase : Set GeodesicState := {q | q.1 ∈ K ∧ A q.1 q.2 q.2 = 1 ∧
    chartB G q.1 q.2 q.2 = 0 ∧ chartB G q.1 q.2 (V q.1) ≤ 0}
  have hAa : Continuous (fun q : GeodesicState => A q.1 q.2 q.2) :=
    (((hA.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hGb : Continuous (fun q : GeodesicState => chartB G q.1 q.2 q.2) :=
    (((hB.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hGt : Continuous (fun q : GeodesicState => chartB G q.1 q.2 (V q.1)) :=
    (((hB.comp continuous_fst).clm_apply continuous_snd).clm_apply (hV.comp continuous_fst))
  obtain ⟨c,hc,hLo⟩ := horizon_generator_uniform_screen_lower K hK A (fun _ => 0) (fun _ => 0)
    continuous_const continuous_const hAa
    (fun _ _ _ => by simp) (fun x hx u _ _ hu => hApos x hx u hu)
  let R := Real.sqrt (1/c)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let F : Set GeodesicState := {q | A q.1 q.2 q.2 = 1 ∧
    chartB G q.1 q.2 q.2 = 0 ∧ chartB G q.1 q.2 (V q.1) ≤ 0}
  have hF : IsClosed F := (isClosed_eq hAa continuous_const).inter
    ((isClosed_eq hGb continuous_const).inter (isClosed_le hGt continuous_const))
  have hPhase : phase = (K ×ˢ closedBall (0:SpaceTimeModel) R) ∩ F := by
    ext q
    constructor
    · rintro ⟨hQ,hU,hN,hT⟩
      refine ⟨⟨hQ,?_⟩,hU,hN,hT⟩
      rw [mem_closedBall,dist_zero_right]
      have hn := hLo q.1 hQ q.2 rfl rfl
      rw [hU] at hn
      have hS : ‖q.2‖^2 ≤ 1/c := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hn)
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1/c),norm_nonneg q.2, hR]
    · rintro ⟨⟨hQ,_⟩,hU,hN,hT⟩
      exact ⟨hQ,hU,hN,hT⟩
  have hp : IsCompact phase := hPhase.symm ▸ (hK.prod (isCompact_closedBall _ _)).inter_right hF
  refine ⟨hp,?_⟩
  intro q hq
  have hn : q.2 ≠ 0 := by
    intro h
    have he := hq.2.1
    rw [h,map_zero] at he
    norm_num at he
  exact ⟨hq.2.2.1.le,lt_of_le_of_ne hq.2.2.2
    (C.pair_ne_zero (hKO hq.1) hn hq.2.2.1.le (C.time q.1 (hKO hq.1)))⟩

end
end EMClassification
#print axioms EMClassification.horizon_original_auxiliary_null_phase_compact
