import TOD4_TOD5_S1_ACTUAL_RETAINED_LORENTZ_FRAME_COMPARES_TRUE_ORIGINAL_CONES_R3
import TOD4_TOD5_S1_ACTUAL_EQUAL_CLOCK_ENDPOINTS_REQUIRE_ONLY_NATIVE_LOCAL_CONTINUITY
import TOD4_TOD5_S1_ACTUAL_SAME_ROUGH_ARC_NATIVE_CORNER_CLOCK_STRICT_SHARP_CHORD_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The actual metric on the same physical graph gives the sharp
slope estimate in the retained Lorentz chart. Test only genuine
nearby future timelike vectors, rather than assuming a Euclidean
slope bound independently of the original metric. -/
theorem ClassificationInput.actualS1_same_physical_graph_future_tangency_pays_nearby_normalized_slope
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (A : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (N : ∀ u v,chartB (coordTensor H.g p) (extChartAt STModel p p) (A u) (A v)=
      -u.1*v.1+inner ℝ u.2 v.2)
    (F : ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
      (extChartAt STModel p p) (A (1,0)))
    (s : SpaceModel→ℝ) (s0 : s 0=0) (C : ContinuousAt s 0)
    (P : Set SpaceModel)
    (weak : ∀ᶠ x in 𝓝 (0:SpaceModel),x∈P→
      DifferentiableAt ℝ s x ∧
      ∀ v : ℝ × SpaceModel,
        ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
          (extChartAt STModel p p+A (s x,x)) (A v)→
        0≤v.1-fderiv ℝ s x v.2) :
    ∀ η>0,∀ᶠ x in 𝓝 (0:SpaceModel),x∈P→
      DifferentiableAt ℝ s x ∧ ‖fderiv ℝ s x‖≤1+η := by
  intro η η0
  let z := extChartAt STModel p p
  let w := fun x=>z+A (s x,x)
  have c : ContinuousAt w 0 :=
    continuousAt_const.add (A.continuous.continuousAt.comp (C.prodMk continuousAt_id))
  have w0 : w 0=z := by
    change z+A (s 0,0)=z
    rw [s0,←Prod.zero_eq_mk,map_zero,add_zero]
  have E : Tendsto w (𝓝 (0:SpaceModel)) (𝓝 z) := by simpa only [w0] using c.tendsto
  have near := H.actualS1_original_retained_lorentz_frame_compares_same_native_future_cones p A N F η η0
  filter_upwards [weak,E.eventually near] with x K W X
  refine ⟨(K X).1,actualS1_same_strict_test_cone_pays_weak_graph_slope (fderiv ℝ s x) (1+η) (by positivity) ?_⟩
  intro u U
  exact sub_nonneg.mp ((K X).2 (1+η,u) (W.2.2 u U))

set_option maxHeartbeats 1500000 in
/-- An actual causal turn on the same visible graph is impossible
as soon as its two original labelled face readings hold and the
old cut and faces carry their actual physical conormal signs.
The proof derives both same-clock endpoint estimates from the
original rough arc and tests the true metric on each graph. -/
theorem ClassificationInput.actualS1_same_original_rough_arc_cannot_turn_on_real_two_face_visible_graph
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l a : ℝ}
    (arc : ActualS1SameOriginalRoughCausalArc H Γ b l) (aI : a∈Ioo (0:ℝ) l)
    (A : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (N : ∀ u v,chartB (coordTensor H.g (b a)) (extChartAt STModel (b a) (b a)) (A u) (A v)=
      -u.1*v.1+inner ℝ u.2 v.2)
    (F : ChartTimelike (coordTensor H.g (b a)) (writtenTime H.timeDirection (b a))
      (extChartAt STModel (b a) (b a)) (A (1,0)))
    (lo hi f : SpaceModel→ℝ) (lo0 : lo 0=0) (hi0 : hi 0=0) (f0 : f 0=0)
    (Cc : Continuous f) (lc : ContinuousAt lo 0) (hc : ContinuousAt hi 0)
    (u v : SpaceModel) (hu : ‖u‖=1) (hv : ‖v‖=1) (uv : u≠v)
    (LD : HasFDerivAt lo (innerSL ℝ v) (0:SpaceModel))
    (HD : HasFDerivAt hi (innerSL ℝ u) (0:SpaceModel)) :
    let p := b a
    let e := extChartAt STModel p
    let z := e p
    let σ := fun s=>(A.symm (e (b s)-z)).2
    let τ := fun s=>(A.symm (e (b s)-z)).1
    let O := {x : SpaceModel | lo x<hi x}
    let W := fun (s : SpaceModel→ℝ) (P : Set SpaceModel)=>
      ∀ᶠ x in 𝓝 (0:SpaceModel),x∈P→DifferentiableAt ℝ s x ∧
        ∀ v : ℝ × SpaceModel,
          ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
            (z+A (s x,x)) (A v)→0≤v.1-fderiv ℝ s x v.2
    (∀ᶠ t in 𝓝[>] a, f (σ t)=τ t ∧ hi (σ t)=τ t) →
    (∀ᶠ t in 𝓝[<] a, f (σ t)=τ t ∧ lo (σ t)=τ t) →
    W f (O∩{x | f x≠lo x ∧ f x≠hi x})→ W lo O→ W hi O→ False := by
  intro p e z σ τ O W pos neg fw lw hw
  obtain ⟨σ0,τ0,σC,τC,sgP,sgN,price⟩ :=
    H.actualS1_same_original_rough_arc_corner_clock_strict_and_sharp_chord arc aI A N F
  have samePos : ∀ᶠ t in 𝓝[>] a,0<τ t ∧ f (σ t)=τ t ∧ hi (σ t)=τ t := sgP.and pos
  have sameNeg : ∀ᶠ t in 𝓝[<] a,τ t<0 ∧ f (σ t)=τ t ∧ lo (σ t)=τ t := sgN.and neg
  have endPts := actualS1_same_rough_corner_clock_endpoints_only_need_true_local_continuity u v hu hv
    lo hi f lo0 hi0 LD HD σ τ a σ0 τ0 σC τC samePos sameNeg price
  have Δ : HasFDerivAt (fun x=>hi x-lo x) (innerSL ℝ (u-v)) (0:SpaceModel) := by
    exact (HD.sub LD).congr_fderiv (by rw [map_sub])
  refine actualS1_original_weak_visible_graph_excludes_true_corner_turn u v hu hv uv lo hi f
    (by simp only [lo0,hi0,sub_zero]) Δ ?_ endPts
  intro η η0
  have C₁ := H.actualS1_same_physical_graph_future_tangency_pays_nearby_normalized_slope
    p A N F f f0 Cc.continuousAt _ fw η η0
  have C₂ := H.actualS1_same_physical_graph_future_tangency_pays_nearby_normalized_slope
    p A N F lo lo0 lc _ lw η η0
  have C₃ := H.actualS1_same_physical_graph_future_tangency_pays_nearby_normalized_slope
    p A N F hi hi0 hc _ hw η η0
  obtain ⟨r,r0,J⟩ := Metric.eventually_nhds_iff.mp (C₁.and (C₂.and C₃))
  exact ⟨r,r0,Cc.continuousOn,fun x X L U=>(J X.1).1 ⟨X.2,L,U⟩,
    fun x X=>(J X.1).2.1 X.2,fun x X=>(J X.1).2.2 X.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_physical_graph_future_tangency_pays_nearby_normalized_slope
#print axioms EMClassification.ClassificationInput.actualS1_same_original_rough_arc_cannot_turn_on_real_two_face_visible_graph

