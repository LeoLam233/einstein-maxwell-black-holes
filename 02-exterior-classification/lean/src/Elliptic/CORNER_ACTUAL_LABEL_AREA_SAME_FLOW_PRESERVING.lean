import TOD4_CORNER_ACTUAL_LABEL_AREA_FROM_ORIGINAL_METRIC_R2

/-! Genuine label isometries preserve the finite area just
constructed from the same angular geometry. Only a Borel
refinement of physical source and target charts is used. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff ENNReal
noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def ActualOriginalAngleMetricAtlas.Isometry
    (A : ActualOriginalAngleMetricAtlas Y) (f : Y≃ₜY) : Prop :=
  ∀ p q z,z∈(A.chart p).target→f ((A.chart p).symm z)∈(A.chart q).source→
    let τ := A.chart q ∘ f ∘ (A.chart p).symm
    DifferentiableAt ℝ τ z ∧ A.metric p z=(sphereTransitionMatrix (fderiv ℝ τ z)).transpose*
      A.metric q (τ z)*sphereTransitionMatrix (fderiv ℝ τ z)

theorem ActualOriginalAngleMetricAtlas.same_actual_label_area_isometry_piece
    (A : ActualOriginalAngleMetricAtlas Y) (ν : Measure Y)
    (read : ∀ p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)
    (f : Y≃ₜY) (I : A.Isometry f) (p q : Y) (K : Set Y) (Km : MeasurableSet K)
    (P : K⊆(A.chart p).source) (Q : MapsTo f K (A.chart q).source) :
    ν (f '' K)=ν K := by
  let e := A.chart p
  let d := A.chart q
  let L := f '' K
  have Lm : MeasurableSet L := f.toMeasurableEquiv.measurableSet_image.mpr Km
  have Ld : L⊆d.source := fun _ ⟨x,X,E⟩=>E ▸ Q X
  have u := congrArg (fun μ : Measure Y=>μ K) (read p)
  have v := congrArg (fun μ : Measure Y=>μ L) (read q)
  rw [Measure.restrict_apply Km,Measure.restrict_apply Km,inter_eq_self_of_subset_left P] at u
  rw [Measure.restrict_apply Lm,Measure.restrict_apply Lm,
    inter_eq_self_of_subset_left (show L⊆(A.chart q).source from Ld)] at v
  change ν L=ν K
  rw [u,v]
  unfold ActualOriginalAngleMetricAtlas.localMeasure
  rw [nullAreaWrittenChartMeasure_apply _ _ _ _ Km,nullAreaWrittenChartMeasure_apply _ _ _ _ Lm,
    inter_eq_self_of_subset_left P,inter_eq_self_of_subset_left (show L⊆(A.chart q).source from Ld)]
  let τ := d ∘ f ∘ e.symm
  have z (x : Y) (X : x∈K) : τ (e x)=d (f x) := by
    unfold τ
    simp only [Function.comp_apply,e.left_inv (P X)]
  have E : τ '' (e '' K)=d '' L := by
    rw [image_image,show L=f '' K from rfl,image_image]
    exact image_congr z
  have inv : InjOn τ (e '' K) := by
    rintro _ ⟨x,X,rfl⟩ _ ⟨y,Y,rfl⟩ R
    rw [z x X,z y Y] at R
    exact congrArg e (f.injective (d.injOn (Q X) (Q Y) R))
  change (_ : Measure LabelPlane) (d '' L)=(_ : Measure LabelPlane) (e '' K)
  rw [←E]
  symm
  refine nullArea_density_transport volume (f':=fderiv ℝ τ)
    (nullArea_regular_image_borel e Km P)
    (E.symm ▸ nullArea_regular_image_borel d Lm Ld) ?_ inv _ _ ?_
  · rintro _ ⟨x,X,rfl⟩
    have h : f (e.symm (e x))∈d.source := by rw [e.left_inv (P X)]; exact Q X
    exact (I p q (e x) (e.map_source (P X)) h).1.hasFDerivAt.hasFDerivWithinAt
  · rintro _ ⟨x,X,rfl⟩
    have h : f (e.symm (e x))∈d.source := by rw [e.left_inv (P X)]; exact Q X
    have k := (I p q (e x) (e.map_source (P X)) h).2
    change A.metric p (e x)=_ at k
    unfold ActualOriginalAngleMetricAtlas.realDensity
    rw [k,chartVolume_pullback,sphereTransitionMatrix_det]

theorem ActualOriginalAngleMetricAtlas.same_actual_label_area_measurePreserving
    [Nonempty Y] [SecondCountableTopology Y]
    (A : ActualOriginalAngleMetricAtlas Y) (ν : Measure Y)
    (read : ∀ p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)
    (f : Y≃ₜY) (I : A.Isometry f) :
    MeasurePreserving f ν ν := by
  let U := fun p=>(A.chart p).source∩f ⁻¹'(A.chart (f p)).source
  have hu (p : Y) : IsOpen (U p) :=
    (A.chart p).open_source.inter ((A.chart (f p)).open_source.preimage f.continuous)
  have hcover : univ⊆⋃ p,U p := fun p _=>
    mem_iUnion.mpr ⟨p,A.centered p,A.centered (f p)⟩
  obtain ⟨seq,hseq⟩ := isLindelof_univ.indexed_countable_subcover U hu hcover
  have hm : Measurable f := f.continuous.measurable
  refine ⟨hm,?_⟩
  ext K Km
  rw [Measure.map_apply hm Km]
  let L := f ⁻¹'K
  have Lm : MeasurableSet L := Km.preimage hm
  obtain ⟨P,hP,hs,hd,hunion⟩ := rayFlux_disjoint_borel_pieces L
    (U∘seq) Lm (fun n=>(hu (seq n)).measurableSet) (fun p _=>hseq (mem_univ p))
  have hi (n : ℕ) : MeasurableSet (f '' P n) :=
    f.toMeasurableEquiv.measurableSet_image.mpr (hP n)
  have hdi : Pairwise (Disjoint on fun n=>f '' P n) := by
    intro i j ij
    apply disjoint_left.mpr
    rintro x ⟨a,Aa,ax⟩ ⟨b,Bb,bx⟩
    have H := f.injective (ax.trans bx.symm)
    exact disjoint_left.mp (hd ij) Aa (H.symm ▸ Bb)
  have K' : f '' L=K := image_preimage_eq K f.surjective
  change ν L=ν K
  rw [←K',←hunion,image_iUnion,measure_iUnion hdi hi,measure_iUnion hd hP]
  apply tsum_congr
  intro n
  exact (A.same_actual_label_area_isometry_piece ν read f I (seq n) (f (seq n)) (P n)
    (hP n) (fun _ X=>(hs n X).1) (fun _ X=>(hs n X).2)).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualOriginalAngleMetricAtlas.same_actual_label_area_isometry_piece
#print axioms EMClassification.Tod4.ActualOriginalAngleMetricAtlas.same_actual_label_area_measurePreserving
