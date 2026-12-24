import GEODESIC_ACTUAL_CHART_CONE_R2
import TOD4_S1_ACTUAL_TEMPORAL_LOCAL_CLOCK_ON_UNIT_CAUSAL

open Set Filter Function Topology Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X]

set_option maxHeartbeats 3600000 in
/-- The whole causal unit cone on a true compact native band
has one signed price against the literal time column. Its
product derivative is a genuine injection into the same
physical Lorentz chart. Choosing this column itself as
observer keeps the sinh height correction's observer
conormal evaluation exactly one. -/
theorem actualS1_one_compact_true_written_metric_pays_its_whole_unit_future_cone_against_the_literal_vertical
    (K : Set X) (Kc : IsCompact K)
    (h : X→(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (hc : ContinuousOn h K)
    (G : Cov2) (O : Set SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (C : ChartCone G O V) (z : X→SpaceTimeModel) (Z : MapsTo z K O)
    (J : X→(ℝ×E)→L[ℝ]SpaceTimeModel)
    (inject : ∀ q∈K,Injective (J q))
    (read : ∀ q∈K,∀ v w,h q v w=chartB G (z q) (J q v) (J q w))
    (vertical : ∀ q∈K,h q (1,0) (1,0)<0) :
    ∃ κ>0,∀ q∈K,∀ u : ℝ×E,‖u‖=1→h q u u≤0→h q u (1,0)≤0→h q u (1,0)≤ -κ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  let time : ℝ×E := (1,0)
  let b (q : K×(ℝ×E)) := h q.1.val
  let A := {q : K×(ℝ×E) | b q q.2 q.2≤0}
  let B := {q : K×(ℝ×E) | b q q.2 time≤0}
  let S := (univ : Set K)×ˢsphere (0:ℝ×E) 1∩A∩B
  have bC : Continuous b := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_fst
  have AC : IsClosed A := isClosed_le
    ((bC.clm_apply continuous_snd).clm_apply continuous_snd) continuous_const
  have BC : IsClosed B := isClosed_le
    ((bC.clm_apply continuous_snd).clm_apply continuous_const) continuous_const
  have compactS : IsCompact S :=
    ((isCompact_univ.prod (isCompact_sphere _ _)).inter_right AC).inter_right BC
  let price (q : K×(ℝ×E)) := -b q q.2 time
  have pC : Continuous price := ((bC.clm_apply continuous_snd).clm_apply continuous_const).neg
  have positive (q : K×(ℝ×E)) (Q : q∈S) : 0<price q := by
    have N : ‖q.2‖=1 := by
      simpa only [mem_sphere,dist_eq_norm,sub_zero] using Q.1.1.2
    have nz : q.2≠0 := by
      intro E
      rw [E,norm_zero] at N
      exact zero_ne_one N
    have Jn : J q.1.val q.2≠0 := fun H=>nz (inject q.1.val q.1.property
      (H.trans (map_zero (J q.1.val)).symm))
    have causal : chartB G (z q.1.val) (J q.1.val q.2) (J q.1.val q.2)≤0 := by
      rw [←read _ q.1.property]
      exact Q.1.2
    have ortho : b q q.2 time≠0 := by
      intro H
      change h q.1.val q.2 time=0 at H
      rw [read _ q.1.property] at H
      have Vn := C.perp _ (Z q.1.property) _ _ Jn causal H
      rw [←read _ q.1.property] at Vn
      exact (not_le_of_gt (vertical _ q.1.property)) Vn
    exact neg_pos.mpr (lt_of_le_of_ne Q.2 ortho)
  by_cases empty : S.Nonempty
  · obtain ⟨z',Z',L⟩ := compactS.exists_isMinOn empty pC.continuousOn
    refine ⟨price z',positive z' Z',?_⟩
    intro q Q v Vv Vc Vf
    let y : K×(ℝ×E) := (⟨q,Q⟩,v)
    have Y : y∈S := ⟨⟨⟨mem_univ _,by simpa only [mem_sphere,dist_eq_norm,sub_zero] using Vv⟩,Vc⟩,Vf⟩
    exact le_neg_of_le_neg (L Y)
  · refine ⟨1,zero_lt_one,?_⟩
    intro q Q v Vv Vc Vf
    let y : K×(ℝ×E) := (⟨q,Q⟩,v)
    have Y : y∈S := ⟨⟨⟨mem_univ _,by simpa only [mem_sphere,dist_eq_norm,sub_zero] using Vv⟩,Vc⟩,Vf⟩
    exact (empty ⟨y,Y⟩).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_compact_true_written_metric_pays_its_whole_unit_future_cone_against_the_literal_vertical
