import TOD4_S1_ACTUAL_BOUNDED_WIDER_LIMIT_GIVES_SAME_FINITE_ORIGINAL_CAUSAL_ARC
import TOD4_S1_ACTUAL_ROUGH_LIMIT_FUTURE_CAUSAL_DERIVATIVE_RECHART

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The definite return curve remains locally Lipschitz, injective
and a.e. genuinely future causal in every actual chart containing
the same event. In particular we may use the selected corner chart
rather than the chart which was used to extract the limit. -/
theorem ClassificationInput.actualS1_same_original_rough_arc_keeps_native_lipschitz_and_ae_causality_in_chosen_chart
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l t : ℝ}
    (A : ActualS1SameOriginalRoughCausalArc H Γ b l) (T : t∈Ioo (0:ℝ) l)
    (q : M) (qT : b t∈(extChartAt STModel q).source) :
    ∃ r>0,∃ C : NNReal,
      let w := (extChartAt STModel q)∘b
      ball t r⊆Ioo (0:ℝ) l ∧
      MapsTo b (ball t r) (extChartAt STModel q).source ∧ LipschitzOnWith C w (ball t r) ∧
      InjOn b (ball t r) ∧
      ∀ᵐ s ∂(volume : Measure ℝ),s∈ball t r→
        DifferentiableAt ℝ w s ∧ ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q) (w s) (deriv w s) := by
  obtain ⟨p,R,m,K,e,R0,m0,sub,src,lip,jet,clk⟩ := A.2.2.2 t T
  let g := (extChartAt STModel p)∘b
  let w := (extChartAt STModel q)∘b
  have B : t∈ball t R := mem_ball_self R0
  have pT := src B
  have tgt : g t∈(extChartAt STModel p).target := (extChartAt STModel p).map_source pT
  have src' : (extChartAt STModel p).symm (g t)∈(extChartAt STModel q).source := by
    change (extChartAt STModel p).symm (extChartAt STModel p (b t))∈_
    rwa [(extChartAt STModel p).left_inv pT]
  have Rg : ContDiffAt ℝ 1 (H.rechart p q) (g t) :=
    (H.actual_rechart_smooth_on_original_overlap p q tgt src').of_le (by simp)
  obtain ⟨C,W,WN,Rlip⟩ := Rg.exists_lipschitzOnWith
  have cg : ContinuousAt g t := (lip.continuousOn t B).continuousAt (isOpen_ball.mem_nhds B)
  have N : ∀ᶠ s in 𝓝 t,s∈ball t R ∧ b s∈(extChartAt STModel q).source ∧ g s∈W :=
    (show ∀ᶠ s in 𝓝 t,s∈ball t R from ball_mem_nhds t R0).and
      ((A.2.1.continuousAt.eventually ((isOpen_extChartAt_source q).mem_nhds qT)).and (cg.eventually WN))
  obtain ⟨r,r0,live⟩ := Metric.eventually_nhds_iff.mp N
  have h (s : ℝ) (S : s∈ball t r) := live S
  have same (s : ℝ) (S : s∈ball t r) : w s=H.rechart p q (g s) :=
    (H.rechart_val (src (h s S).1) q).symm
  have L : LipschitzOnWith (C*K) w (ball t r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s S u U
    rw [same s S,same u U]
    have B := Rlip.dist_le_mul (g s) (h s S).2.2 (g u) (h u U).2.2
    have P := lip.dist_le_mul s (h s S).1 u (h u U).1
    exact B.trans ((mul_le_mul_of_nonneg_left P C.coe_nonneg).trans_eq (by push_cast; ring))
  refine ⟨r,r0,C*K,fun s S=>sub (h s S).1,fun s S=>(h s S).2.1,L,?_,?_⟩
  · intro s S u U E
    have ne (a c : ℝ) (aR : a∈ball t R) (cR : c∈ball t R) (ac : a<c) (e' : b a=b c) : False := by
      have J := clk a aR c cR ac.le
      rw [e',sub_self,map_zero] at J
      exact (mul_pos m0 (sub_pos.mpr ac)).not_ge J
    rcases lt_trichotomy s u with B | B | B
    · exact (ne s u (h s S).1 (h u U).1 B E).elim
    · exact B
    · exact (ne u s (h u U).1 (h s S).1 B E.symm).elim
  · filter_upwards [jet] with s J S
    have sp := (h s S).1
    exact H.actualS1_same_rough_curve_original_future_derivative_recharts p q b s A.2.1.continuousAt
      (src sp) (h s S).2.1 (J sp).1 (J sp).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_rough_arc_keeps_native_lipschitz_and_ae_causality_in_chosen_chart

