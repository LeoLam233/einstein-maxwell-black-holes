import GEODESIC_ACTUAL_NORMAL_COMPARISON_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A fixed temporal covector stays strictly positive on all
future unit cone directions in one smaller actual written box.
The same compact direction family supplies one common margin. -/
theorem horizon_actual_fixed_temporal_covector_cone_buffer
    (B : SpaceTimeModel → ChartBilinear) (T : SpaceTimeModel → SpaceTimeModel)
    (p : SpaceTimeModel) (r : ℝ) (hr : 0 < r)
    (hB : ContinuousOn B (closedBall p r)) (hT : ContinuousOn T (closedBall p r))
    (L : SpaceTimeModel →L[ℝ] ℝ)
    (hL : ∀ v : SpaceTimeModel, ‖v‖ = 1 → B p v v ≤ 0 → B p v (T p) ≤ 0 → 0 < L v) :
    ∃ ε m : ℝ, 0 < ε ∧ 0 < m ∧
      ∀ x ∈ ball p ε, ∀ v : SpaceTimeModel,
        ‖v‖ = 1 → B x v v ≤ 0 → B x v (T x) ≤ 0 → m ≤ L v := by
  let C := closedBall p r ×ˢ sphere (0:SpaceTimeModel) 1
  let P := fun w : SpaceTimeModel × SpaceTimeModel => B w.1 w.2 w.2
  let Q := fun w : SpaceTimeModel × SpaceTimeModel => B w.1 w.2 (T w.1)
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hxMap : MapsTo Prod.fst C (closedBall p r) := fun _ hx => hx.1
  have hBc := hB.comp continuous_fst.continuousOn hxMap
  have hTc := hT.comp continuous_fst.continuousOn hxMap
  have hP : ContinuousOn P C := (hBc.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hQ : ContinuousOn Q C := (hBc.clm_apply continuous_snd.continuousOn).clm_apply hTc
  let D := (C ∩ P ⁻¹' Iic 0) ∩ (C ∩ Q ⁻¹' Iic 0)
  have hD : IsCompact D := hC.of_isClosed_subset
    ((hP.preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic).inter
      (hQ.preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic))
    (fun _ hw => hw.1.1)
  let Ω := (fun w : SpaceTimeModel × SpaceTimeModel => L w.2)
  let E := D ∩ Prod.fst ⁻¹' {p}
  have hE : IsCompact E := hD.inter_right (isClosed_singleton.preimage continuous_fst)
  have hAt (w : SpaceTimeModel × SpaceTimeModel) (hw : w ∈ E) : 0 < Ω w := by
    have hp' : w.1 = p := hw.2
    have hNorm : ‖w.2‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hw.1.1.1.2
    exact hL w.2 hNorm (hp' ▸ hw.1.1.2) (hp' ▸ hw.1.2.2)
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ E, m < Ω w := by
    by_cases hNe : E.Nonempty
    · obtain ⟨w,hw,hMin⟩ := hE.exists_isMinOn hNe (L.continuous.comp continuous_snd).continuousOn
      exact ⟨Ω w / 2,half_pos (hAt w hw),fun _ hy => (half_lt_self (hAt w hw)).trans_le (hMin hy)⟩
    · exact ⟨1,zero_lt_one,fun w hw => (hNe ⟨w,hw⟩).elim⟩
  obtain ⟨m,hm,hM⟩ := hm
  let W := (Prod.fst : SpaceTimeModel × SpaceTimeModel → SpaceTimeModel) '' (D ∩ Ω ⁻¹' Iic m)
  have hW : IsClosed W :=
    ((hD.inter_right (isClosed_Iic.preimage (L.continuous.comp continuous_snd))).image continuous_fst).isClosed
  have hpW : p ∉ W := by
    rintro ⟨w,hw,hp'⟩
    exact (not_le_of_gt (hM w ⟨hw.1,hp'⟩)) hw.2
  obtain ⟨δ,hδ,hRoom⟩ := Metric.mem_nhds_iff.mp (hW.isOpen_compl.mem_nhds hpW)
  let ε := min r δ
  refine ⟨ε,m,lt_min hr hδ,hm,?_⟩
  intro x hx v hUnit hV hQt
  have hR : x ∈ closedBall p r := ball_subset_closedBall
    (ball_subset_ball (min_le_left r δ) hx)
  have hN : v ∈ sphere (0:SpaceTimeModel) 1 := by simpa only [mem_sphere,dist_zero_right] using hUnit
  have hxW : x ∉ W := hRoom (ball_subset_ball (min_le_right r δ) hx)
  by_contra! hF
  exact hxW ⟨(x,v),⟨⟨⟨⟨hR,hN⟩,hV⟩,⟨⟨hR,hN⟩,hQt⟩⟩,hF.le⟩,rfl⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_fixed_temporal_covector_cone_buffer
