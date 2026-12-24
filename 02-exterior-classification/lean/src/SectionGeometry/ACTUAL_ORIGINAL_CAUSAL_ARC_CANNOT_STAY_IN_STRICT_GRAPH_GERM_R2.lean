import TOD4_S1_ACTUAL_BOUNDED_WIDER_LIMIT_GIVES_SAME_FINITE_ORIGINAL_CAUSAL_ARC
import TOD4_S1_ACTUAL_ROUGH_LIMIT_FUTURE_CAUSAL_DERIVATIVE_RECHART

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A strictly spacelike original graph piece, or a corner stratum
contained in one, tested in just one of the genuine native charts.
The strict speed does not depend on another auxiliary clock. -/
def ActualS1StrictConormalGerm
    (H : ClassificationInput (M:=M) (S:=S)) (G : Set M) (x : M) : Prop :=
  ∃ (p : M) (O : Set M) (d : SpaceTimeModel→ℝ),
    IsOpen O ∧ x∈O ∧ O⊆(extChartAt STModel p).source ∧
    ∀ y∈O, y∈G→
      let a := extChartAt STModel p y
      d a=0 ∧ DifferentiableAt ℝ d a ∧
        ∀ v,ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) a v→fderiv ℝ d a v≠0

/-- An actual bounded rough limit arc cannot even stay locally on
such an original stratum: the very same a.e. causal derivative is
transferred to its defining chart, where differentiating d(c)=0
contradicts strict conormality. Endpoints are not differentiated. -/
theorem ClassificationInput.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ
    (H : ClassificationInput (M:=M) (S:=S)) {Γ G : Set M} {b : ℝ→M} {l t : ℝ}
    (A : ActualS1SameOriginalRoughCausalArc H Γ b l) (T : t∈Ioo (0:ℝ) l)
    (germ : ActualS1StrictConormalGerm H G (b t)) :
    ¬(∀ᶠ s in 𝓝 t,b s∈G) := by
  intro confined
  obtain ⟨p,O,d,Oo,X,Op,strict⟩ := germ
  obtain ⟨q,r,m,L,ell,r0,_m0,_rin,qr,_lip,aej,_price⟩ := A.2.2.2 t T
  obtain ⟨δ,δ0,D⟩ := Metric.mem_nhds_iff.mp confined
  let W := (ball t r ∩ b ⁻¹' O) ∩ ball t δ
  have Wo : IsOpen W := (isOpen_ball.inter (Oo.preimage A.2.1)).inter isOpen_ball
  have Wt : t∈W := ⟨⟨mem_ball_self r0,X⟩,mem_ball_self δ0⟩
  let e := extChartAt STModel p
  let c := e∘b
  have z (s : ℝ) (S : s∈W) : d (c s)=0 := (strict _ S.1.2 (D S.2)).1
  have bad : ∀ᵐ s ∂(volume : Measure ℝ),s∉W := by
    filter_upwards [aej] with s J S
    have Sg := strict _ S.1.2 (D S.2)
    obtain ⟨dd,cc⟩ := J S.1.1
    obtain ⟨Dc,Cc⟩ := H.actualS1_same_rough_curve_original_future_derivative_recharts q p b s
      A.2.1.continuousAt (qr S.1.1) (Op S.1.2) dd cc
    have d1 : HasDerivAt (d∘c) (fderiv ℝ d (c s) (deriv c s)) s :=
      Sg.2.1.hasFDerivAt.comp_hasDerivAt s Dc.hasDerivAt
    have E : (fun _ : ℝ=>(0:ℝ))=ᶠ[𝓝 s]d∘c :=
      (show ∀ᶠ y in 𝓝 s,y∈W from Wo.mem_nhds S).mono fun y Y=>(z y Y).symm
    have d0 : HasDerivAt (fun _ : ℝ=>(0:ℝ)) (fderiv ℝ d (c s) (deriv c s)) s :=
      d1.congr_of_eventuallyEq E
    exact (Sg.2.2 _ Cc) (d0.unique (hasDerivAt_const s (0:ℝ)))
  have n : (volume : Measure ℝ) W=0 := by simpa only [not_not,ofPred_mem_eq] using ae_iff.mp bad
  exact (Wo.measure_pos volume ⟨t,Wt⟩).ne' n

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ
