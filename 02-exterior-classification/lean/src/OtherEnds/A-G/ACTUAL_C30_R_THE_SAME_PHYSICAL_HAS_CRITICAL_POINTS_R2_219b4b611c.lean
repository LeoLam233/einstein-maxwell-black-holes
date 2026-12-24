import TOD4_CORNER_ACTUAL_ANGLE_SIGNED_ON_TRUE_LABEL_AREA_R2
import DOC_ACTUAL_FLOWBOX_GLOBAL_AFFINE_TIME_R2
import Mathlib.MeasureTheory.Integral.Prod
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

open MeasureTheory Tod4

/-- One area for every radius and every test. The signed coefficient is
1−Yh, not |1−Yh|. Neither h nor its derivatives need be bounded as the
radius approaches an end. The last identity evaluates the test on the
original spacetime graph, rather than on a separately supplied map. -/
theorem ClassificationInput.other_end_actual_the_signed_degree_one_test_of_the_genuine_graph_uses_one_original_angle_area_on_the_whole_open_collar_and_the_same_physical_orbit_projection
    (H:ClassificationInput (M:=M) (S:=S))
    {R C:Type*} [MetricSpace R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace C] [Nonempty C] [SecondCountableTopology C]
    (A:ActualOriginalAngleMetricAtlas C) (P:ℝ→C≃ₜC)
    (pc:Continuous (fun z:ℝ×C=>P z.1 z.2))
    (idP:∀ y,P 0 y=y) (law:∀ s t y,P (s+t) y=P s (P t y))
    (geo:∀s,A.Isometry (P s)) :
    ∃ν:Measure C,IsFiniteMeasure ν ∧
      (∀p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source) ∧
    ∀ (μ:Measure R) [SFinite μ] [IsLocallyFiniteMeasure μ],
    ∀ (h v:R×C→ℝ),Continuous h→Continuous v→
      (∀ r y,HasDerivAt (fun t=>h (r,P t y)) (v (r,y)) 0) →
      let L:R×C→R×C:=fun z=>(z.1,P (-h z) z.2)
      (∀ f:R×C→ℝ,Continuous f→HasCompactSupport f→
        HasCompactSupport (fun z=>(1-v z)*f (L z)) ∧
        (∫ z,(1-v z)*f (L z) ∂(μ.prod ν))=∫ z,f z ∂(μ.prod ν)) ∧
      ∀ (i:R×C→H.actualOutsideOpen) (d:R×C→ℝ) (η:OrbitSpace H.flow H.outside→ℝ),
        let b:=H.actualOrbitProjection ∘ i
        let J:R×C→H.actualOutsideOpen:=fun z=>restrictedOrbitFlow H.flow H.outside
          (fun t _ hu=>H.outside_stationary t hu) (h z) (i (L z))
        Continuous (fun z=>d z*η (b z))→HasCompactSupport (fun z=>d z*η (b z))→
        (∫ z,(1-v z)*(d (L z)*η (H.actualOrbitProjection (J z))) ∂(μ.prod ν))=
          ∫ z,d z*η (b z) ∂(μ.prod ν) := by
  classical
  obtain ⟨ν,N,read⟩:=A.same_actual_label_area_exists
  let _ : IsFiniteMeasure ν := N
  refine ⟨ν,N,read,?_⟩
  intro μ mS mL h v hc vc along L
  have lc : Continuous L := continuous_fst.prodMk (pc.comp (hc.neg.prodMk continuous_snd))
  have tests (f:R×C→ℝ) (fc:Continuous f) (fs:HasCompactSupport f) :
      HasCompactSupport (fun z=>(1-v z)*f (L z)) ∧
      (∫ z,(1-v z)*f (L z) ∂(μ.prod ν))=∫ z,f z ∂(μ.prod ν) := by
    let g:=fun z=>(1-v z)*f (L z)
    have gc:Continuous g:=(continuous_const.sub vc).mul (fc.comp lc)
    let K:Set (R×C):=(Prod.fst '' tsupport f) ×ˢ (univ:Set C)
    have testK:IsCompact (tsupport f):=fs
    have kC:IsCompact K:=(testK.image continuous_fst).prod isCompact_univ
    have gK:HasCompactSupport g:=by
      apply kC.of_isClosed_subset isClosed_closure
      refine closure_minimal ?_ kC.isClosed
      intro z hz
      have hig:f (L z)≠0:=by
        intro h0
        apply hz
        change (1-v z)*f (L z)=0
        rw [h0,mul_zero]
      exact ⟨⟨L z,subset_closure hig,rfl⟩,mem_univ _⟩
    refine ⟨gK,?_⟩
    change (∫ z,g z ∂(μ.prod ν))=∫ z,f z ∂(μ.prod ν)
    rw [integral_prod _ (gc.integrable_of_hasCompactSupport gK),
      integral_prod _ (fc.integrable_of_hasCompactSupport fs)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro r
    let slice:C→R×C:=fun y=>(r,y)
    have cs:Continuous slice:=continuous_const.prodMk continuous_id
    exact actualOriginalAngle_fixed_true_label_area_preserves_every_signed_integral
      A ν read P (h∘slice) (f∘slice) (v∘slice) pc (hc.comp cs) (fc.comp cs)
      (vc.comp cs) idP law geo (along r)
  refine ⟨tests,?_⟩
  intro i d η b J fc fs
  have pr(z:R×C):H.actualOrbitProjection (J z)=b (L z):=by
    apply Eq.symm
    exact Quotient.sound ⟨h z,rfl⟩
  have s:=(tests (fun z=>d z*η (b z)) fc fs).2
  simpa only [pr] using s
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_signed_degree_one_test_of_the_genuine_graph_uses_one_original_angle_area_on_the_whole_open_collar_and_the_same_physical_orbit_projection
