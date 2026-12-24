import TOD4_CORNER_ACTUAL_S1_NATIVE_LOCAL_CURRENT_ZERO_EXTENSION_R3
import TOD4_CORNER_ACTUAL_S1_LOCAL_PROJECTION_TRANSITION
import TOD4_CORNER_ACTUAL_S1_PROPER_TARGET_CHART_TEST_SUPPORT_R2
import TOD4_CORNER_ACTUAL_S1_SIGNED_PROPER_STOKES_R4

/-! Signed exact test for a real quotient chart, without replacing
the quotient by an entire Cartesian target. True properness keeps
the same pulled-back current compact inside the chart preimage. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory TopologicalSpace
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

theorem actualOriginalProjection_local_target_compact_exact_signed_test_vanishes
    {M Q : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M] [TopologicalSpace Q]
    (A : ActualSpatialMetricAtlas M) (P : M→Q) (proper : IsProperMap P) (Pc : Continuous P)
    (e : OpenPartialHomeomorph Q SpaceModel)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e ∘ P) p)
      (actualOriginalLocalProjectionChartDomain A (P ⁻¹' e.source) p))
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (J : SpaceModel→Tangent) (Js : ∀ i,ContDiff ℝ ∞ (fun y=>J y i))
    (Jdiv : Continuous (actualSpatialCoordinateDivergence J))
    (K : Set SpaceModel) (Kc : IsCompact K) (Kt : K⊆e.target)
    (off : ∀ y∉K,J y=0 ∧ actualSpatialCoordinateDivergence J y=0) :
    (∫ x,(P ⁻¹' e.source).indicator
      (actualOriginalProjectionGlobalSignedScalar A (e ∘ P) (actualSpatialCoordinateDivergence J)) x ∂A.volume)=0 := by
  let O := P ⁻¹' e.source
  let L := P ⁻¹' (e.symm '' K)
  let H := e ∘ P
  let D := actualOriginalProjectionGlobalSignedScalar A H (actualSpatialCoordinateDivergence J)
  let f := actualSpatialCoordinateDivergence J
  have Oo : IsOpen O := e.open_source.preimage Pc
  obtain ⟨LK,LO,KL⟩ :=
    actualOriginalProjection_true_target_chart_compact_support_lifts_to_same_source P proper e K Kc Kt
  have Ho (x : M) (X : x∈O) (Xi : x∉L) : H x∉K := fun KX=>Xi ((KL x).mpr ⟨X,KX⟩)
  have Go (p : M) :
      IsOpen (actualOriginalLocalProjectionChartDomain A O p) :=
    actualOriginalLocalProjectionChartDomain_open A O Oo p
  have rd (p x : M) (X : x∈(A.chart p).source) (Y : x∈O) :
      A.chart p x∈actualOriginalLocalProjectionChartDomain A O p :=
    ⟨(A.chart p).map_source X,by change (A.chart p).symm (A.chart p x)∈O; rwa [(A.chart p).left_inv X]⟩
  have diff (p x : M) (X : x∈(A.chart p).source) (Y : x∈O) :
      DifferentiableAt ℝ (actualOriginalProjectionWriting A H p) (A.chart p x) :=
    ((C p _ (rd p x X Y)).contDiffAt ((Go p).mem_nhds (rd p x X Y))).differentiableAt (by simp)
  let W := fun p=>actualOriginalSignedPiolaVector (A.metric p) (actualOriginalProjectionWriting A H p) J
  have Vr (p : M) (y : SpaceModel) (Y : y∈actualOriginalLocalProjectionChartDomain A O p) :
      D ((A.chart p).symm y)=actualOriginalSignedPiolaScalar
       (A.metric p) (actualOriginalProjectionWriting A H p) f y := by
    let x := (A.chart p).symm y
    have X := (A.chart p).map_target Y.1
    have S := (actualOriginalProjection_native_signed_current_on_local_overlap A H J f p x x
      ⟨X,A.memSource x⟩ (diff x x (A.memSource x) Y.2) (sg p x x ⟨X,A.memSource x⟩)).2
    rw [(A.chart p).right_inv Y.1] at S
    exact S.symm
  have Dc : ContinuousOn D O := by
    intro x X
    let z := A.chart x x
    let U := actualOriginalLocalProjectionChartDomain A O x
    let S := actualOriginalSignedPiolaScalar (A.metric x) (actualOriginalProjectionWriting A H x) f
    have Xu := rd x x (A.memSource x) X
    have Qc : ContinuousAt S z :=
      (actualOriginalProjection_local_signed_scalar_is_continuousOn U (Go x) (A.metric x)
        (actualOriginalProjectionWriting A H x) (fun i j=>(A.metricSmooth x i j).mono inter_subset_left)
        (fun y Y=>A.metricPositive x y Y.1) (C x) f Jdiv).continuousAt ((Go x).mem_nhds Xu)
    have tc : ContinuousAt (S ∘ A.chart x) x := Qc.comp
      ((A.chart x).continuousOn.continuousAt ((A.chart x).open_source.mem_nhds (A.memSource x)))
    have N : D=ᶠ[𝓝 x] S ∘ A.chart x := by
      filter_upwards [Oo.eventually_mem X,(A.chart x).open_source.eventually_mem (A.memSource x)] with y Y Z
      have E := Vr x _ (rd x y Z Y)
      rwa [(A.chart x).left_inv Z] at E
    exact (tc.congr N.symm).continuousWithinAt
  have rW (p : M) (y : SpaceModel) (Y : y∈actualOriginalLocalProjectionChartDomain A O p) :
      (∑ i : Ix3,normCutSpatialPartial
        (fun z=>actualHorizontalChartDensity (A.metric p) z*W p z i) y i)=
      actualHorizontalChartDensity (A.metric p) y*D ((A.chart p).symm y) := by
    rw [Vr p y Y]
    exact actualOriginalProjection_local_signed_divergence_is_same_physical_scalar
      _ (Go p) (A.metric p) (actualOriginalProjectionWriting A H p) J
      (C p) Js (fun y Y=>A.metricPositive p y Y.1) y Y
  have offW (p : M) (y : SpaceModel) (Y : y∈actualOriginalLocalProjectionChartDomain A O p)
      (N : (A.chart p).symm y∉L) : W p y=0 := by
    have Q := (off _ (Ho ((A.chart p).symm y) Y.2 N)).1
    change J (actualOriginalProjectionWriting A H p y)=0 at Q
    unfold W actualOriginalSignedPiolaVector actualSpatialPiolaDensity
    rw [Q,Matrix.mulVec_zero,smul_zero]
    rfl
  have offD (x : M) (X : x∈O) (N : x∉L) : D x=0 := by
    have E : actualOriginalProjectionWriting A H x (A.chart x x)=H x := by
      unfold actualOriginalProjectionWriting
      rw [Function.comp_apply,(A.chart x).left_inv (A.memSource x)]
    have V : actualSpatialCoordinateDivergence J (H x)=0 := (off _ (Ho x X N)).2
    unfold D actualOriginalProjectionGlobalSignedScalar actualOriginalSignedPiolaScalar
    rw [E,V,mul_zero,zero_div]
  obtain ⟨G,Gread,Goff⟩ :=
    actualOriginalLocalPiola_zero_extend_by_support_in_open_source A O L Oo LK LO W D
      (fun p=>actualOriginalProjection_local_signed_Piola_vector_is_smooth _ (Go p) _
        _ J (C p) Js (fun i j=>(A.metricSmooth p i j).mono inter_subset_left)
        (fun y Y=>A.metricPositive p y Y.1))
      (fun p q x X Y=>(actualOriginalProjection_native_signed_current_on_local_overlap A H J f p q x X
        (diff q x X.2 Y) (sg p q x X)).1)
      Dc rW offW offD
  have Z : O.indicator D=G.divergence := by
    funext x
    by_cases X : x∈O
    · rw [indicator_of_mem X,Gread x X]
    · rw [indicator_of_notMem X,(Goff x (fun Y=>X (LO Y))).1]
  change (∫ x,O.indicator D x ∂A.volume)=0
  rw [Z]
  exact G.compact_actual_divergence_zero compatible L LK Goff

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_local_target_compact_exact_signed_test_vanishes
