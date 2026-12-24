import TOD6_OTHER_END_ACTUAL_THE_WRITTEN_PAIRING_OF_ANY_GENUINE_TUBE_COLUMN_WITH_THE_TRUE_PHYSICAL_TIME_DIRECTION_IS_ITS_INTRINSIC_MANIFOLD_COLUMN_PAIRING_IN_EVERY_ORIGINAL_CHART
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_FOUR_COLUMN_UNIT_SPHERE_JACOBIAN_MARGIN_IS_THE_SAME_LOWER_OPERATOR_PRICE_ON_ALL_DISPLACEMENTS_AND_IMPLIES_GENUINE_CHART_INJECTIVITY
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_intrinsic_tube_slots_and_the_unit_Jacobian_margin_give_the_terminal_written_finite_physical_point_in_the_actual_chart
    (H:ClassificationInput (M:=M) (S:=S)) {B:Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] [FiniteDimensional ℝ B]
    (F:ℝ×(B×ℝ)→M) (κ:ℝ→ℝ) (p:M) (q:ℝ×(B×ℝ)) (C lower amin amax α d:ℝ)
    (hmin:amin≤α) (hmax:α≤amax) (hd:0<d) (hs:∀ᶠ x in 𝓝 q,F x∈(extChartAt STModel p).source)
    (hC:ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ F) q)
    (hJ:∀ v:ℝ×(B×ℝ),‖v‖=1 → d≤‖fderiv ℝ ((extChartAt STModel p) ∘ F) q v‖):
    let A:=mfderiv 𝓘(ℝ,ℝ×(B×ℝ)) STModel F q
    let N:=A (horizonTubeR (B:=B))
    let U:=A (horizonTubeS (B:=B))
    let W:=fun b:B => A (horizonTubeB b)
    let g:=H.g (F q)
    (g N N=0 ∧ g N U=α ∧ (∀ b:B,g N (W b)=0) ∧ 0<g N (H.timeDirection (F q)) ∧
      |g U U+2*α*κ q.1*q.2.2|≤C*q.2.2^2 ∧ (∀ b:B,|g U (W b)|≤C*(q.2.2*‖b‖)) ∧
      ∀ b:B,lower*‖b‖^2≤g (W b) (W b)) →
      Nonempty (H.FinitePhysicalTubePoint F κ C lower amin amax q):=by
  dsimp only
  rintro ⟨hrr,hrs,hrb,hori,hss,hsb,hbb⟩
  let e:=extChartAt STModel p
  let J:=fderiv ℝ (e ∘ F) q
  let L:=chartB (coordTensor H.g p) (e (F q))
  let A:=mfderiv 𝓘(ℝ,ℝ×(B×ℝ)) STModel F q
  let r:=horizonTubeR (B:=B)
  let s:=horizonTubeS (B:=B)
  have hi:=actual_original_signed_unit_column_margin_is_the_same_lower_operator_price_on_every_tangent_displacement J d hd hJ
  have hD:=hC.differentiableAt (by norm_num)
  have read(u v:ℝ×(B×ℝ)):L (J u) (J v)=H.g (F q) (A u) (A v):=
    (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p F q u v hs hD).2
  have hTime:L (J r) (writtenTime H.timeDirection p (e (F q)))=H.g (F q) (A r) (H.timeDirection (F q)):=
    H.other_end_actual_any_native_C2_tube_reads_the_same_written_pairing_of_a_true_column_with_the_physical_time_direction F p q r hs hD
  refine ⟨⟨p,hs.self_of_nhds,hC,hi.2,α,hmin,hmax,?_⟩⟩
  refine ⟨(read r r).trans hrr,(read r s).trans hrs,fun b => (read r (horizonTubeB b)).trans (hrb b),hTime.symm ▸ hori,?_,?_,?_⟩
  · change |L (J s) (J s)+2*α*κ q.1*q.2.2|≤_
    rw [read];exact hss
  · intro b
    change |L (J s) (J (horizonTubeB b))|≤_
    rw [read];exact hsb b
  · intro b
    change _≤L (J (horizonTubeB b)) (J (horizonTubeB b))
    rw [read];exact hbb b
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_intrinsic_tube_slots_and_the_unit_Jacobian_margin_give_the_terminal_written_finite_physical_point_in_the_actual_chart
