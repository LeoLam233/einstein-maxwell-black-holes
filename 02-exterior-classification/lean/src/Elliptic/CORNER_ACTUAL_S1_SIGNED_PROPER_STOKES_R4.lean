import TOD4_CORNER_ACTUAL_S1_SIGNED_ONE_PROJECTION_GLUE_R2
import TOD4_CORNER_ACTUAL_S1_SIGNED_NATIVE_DENSITY_LOCAL_R2
import Mathlib.Topology.Maps.Proper.Basic

/-! A proper actual projection sends an exact compact test to a
global exact current on its original oriented source. This does not
assume that any of its finite-radius fibers are transverse. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory TopologicalSpace
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

def actualOriginalProjectionGlobalSignedScalar {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel) (f : SpaceModel→ℝ) (x : M) : ℝ :=
  actualOriginalSignedPiolaScalar (A.metric x) (actualOriginalProjectionWriting A P x) f (A.chart x x)

theorem actualOriginalProjection_same_global_scalar_chart
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A P p) (A.chart p).target)
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (f : SpaceModel→ℝ) (p : M) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    actualOriginalProjectionGlobalSignedScalar A P f ((A.chart p).symm y)=
    actualOriginalSignedPiolaScalar (A.metric p) (actualOriginalProjectionWriting A P p) f y := by
  let x := (A.chart p).symm y
  have X : x∈(A.chart p).source := (A.chart p).map_target Y
  have H := (actualOriginalProjection_one_native_signed_current_on_overlap A P C sg
    (fun _=>0) f p x x ⟨X,A.memSource x⟩).2
  rw [(A.chart p).right_inv Y] at H
  exact H.symm

theorem actualOriginalProjection_local_signed_scalar_is_continuousOn
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpatialCov2) (P : SpaceModel→SpaceModel)
    (hsmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (pos : ∀ y∈O,0<(h y).det) (Psmooth : ContDiffOn ℝ ∞ P O)
    (f : SpaceModel→ℝ) (F : Continuous f) :
    ContinuousOn (actualOriginalSignedPiolaScalar h P f) O := by
  have Pj (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualSpatialJacobian P y a b) O := by
    let r : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
    simp_rw [actualSpatialJacobian,actual_spatial_transfer_axis]
    change ContDiffOn ℝ ∞ (fun y=>r (fderiv ℝ P y (endUnitAxis b))) O
    exact r.contDiff.comp_contDiffOn ((Psmooth.fderiv_of_isOpen Oo (m:=∞) (by simp)).clm_apply
      (contDiffOn_const (c:=endUnitAxis b)))
  have j := (actualMatrix_det_contDiffOn O (actualSpatialJacobian P) Pj).continuousOn
  have d := ((actualMatrix_det_contDiffOn O h hsmooth).sqrt (fun y Y=>(pos y Y).ne')).continuousOn
  unfold actualOriginalSignedPiolaScalar
  exact (j.mul (F.comp_continuousOn Psmooth.continuousOn)).div d (fun y Y=>(Real.sqrt_pos.2 (pos y Y)).ne')

theorem actualOriginalProjection_same_global_signed_scalar_continuous
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A P p) (A.chart p).target)
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (f : SpaceModel→ℝ) (F : Continuous f) :
    Continuous (actualOriginalProjectionGlobalSignedScalar A P f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  let a := actualOriginalSignedPiolaScalar (A.metric x) (actualOriginalProjectionWriting A P x) f
  have X := A.memSource x
  have A' : ContinuousAt a (e x) :=
    (actualOriginalProjection_local_signed_scalar_is_continuousOn e.target e.open_target (A.metric x)
      (actualOriginalProjectionWriting A P x) (A.metricSmooth x) (A.metricPositive x) (C x) f F).continuousAt
        (e.open_target.mem_nhds (e.map_source X))
  have B : ContinuousAt (a ∘ e) x := A'.comp
    (e.continuousOn.continuousAt (e.open_source.mem_nhds X))
  have E : actualOriginalProjectionGlobalSignedScalar A P f=ᶠ[𝓝 x] a ∘ e := by
    filter_upwards [e.open_source.eventually_mem X] with y Y
    have V := actualOriginalProjection_same_global_scalar_chart A P C sg f x _ (e.map_source Y)
    rw [e.left_inv Y] at V
    exact V
  exact B.congr E.symm

theorem actualOriginalProjection_compact_exact_test_global_signed_stokes
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel) (proper : IsProperMap P)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A P p) (A.chart p).target)
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (J : SpaceModel→Tangent) (Jsmooth : ∀ i,ContDiff ℝ ∞ (fun x=>J x i))
    (K : Set SpaceModel) (Kc : IsCompact K)
    (off : ∀ y∉K,J y=0 ∧ actualSpatialCoordinateDivergence J y=0) :
    (∫ x,actualOriginalProjectionGlobalSignedScalar A P (actualSpatialCoordinateDivergence J) x ∂A.volume)=0 := by
  let D := actualSpatialCoordinateDivergence J
  have DC (i : Ix3) : Continuous (fun x=>normCutSpatialPartial (fun y=>J y i) x i) :=
    (((Jsmooth i).fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous
  have d : Continuous D := by
    unfold D actualSpatialCoordinateDivergence
    simp only [Fin.sum_univ_three]
    exact ((DC 0).add (DC 1)).add (DC 2)
  let V : RestActualSpatialDivergenceField A :=
    { vector := fun p=>actualOriginalSignedPiolaVector (A.metric p) (actualOriginalProjectionWriting A P p) J
      smooth := fun p=>actualOriginalProjection_local_signed_Piola_vector_is_smooth
        (A.chart p).target (A.chart p).open_target (A.metric p) (actualOriginalProjectionWriting A P p)
        J (C p) Jsmooth (A.metricSmooth p) (A.metricPositive p)
      changes := fun p q x X=>(actualOriginalProjection_one_native_signed_current_on_overlap A P C sg J D p q x X).1
      divergence := actualOriginalProjectionGlobalSignedScalar A P D
      divContinuous := actualOriginalProjection_same_global_signed_scalar_continuous A P C sg D d
      actual_div := by
        intro p y Y
        rw [actualOriginalProjection_same_global_scalar_chart A P C sg D p y Y]
        exact actualOriginalProjection_local_signed_divergence_is_same_physical_scalar
          (A.chart p).target (A.chart p).open_target (A.metric p) (actualOriginalProjectionWriting A P p)
          J (C p) Jsmooth (A.metricPositive p) y Y }
  change (∫ x,V.divergence x ∂A.volume)=0
  apply V.compact_actual_divergence_zero compatible (P⁻¹'K) (proper.isCompact_preimage Kc)
  intro x X
  have Ev : actualOriginalProjectionWriting A P x (A.chart x x)=P x := by
    unfold actualOriginalProjectionWriting
    rw [Function.comp_apply,(A.chart x).left_inv (A.memSource x)]
  obtain ⟨J0,D0⟩ := off (P x) X
  change D (P x)=0 at D0
  refine ⟨?_,?_⟩
  · change actualOriginalProjectionGlobalSignedScalar A P D x=0
    unfold actualOriginalProjectionGlobalSignedScalar actualOriginalSignedPiolaScalar
    rw [Ev,D0,mul_zero,zero_div]
  · change actualOriginalSignedPiolaVector (A.metric x) (actualOriginalProjectionWriting A P x) J (A.chart x x)=0
    unfold actualOriginalSignedPiolaVector actualSpatialPiolaDensity
    rw [Ev,J0,Matrix.mulVec_zero,smul_zero]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_same_global_scalar_chart
#print axioms EMClassification.Tod4.actualOriginalProjection_same_global_signed_scalar_continuous
#print axioms EMClassification.Tod4.actualOriginalProjection_compact_exact_test_global_signed_stokes
