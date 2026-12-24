import integration_tod3.SpinActualSpatialVolumeAtlas

/-! A true smooth metric isometry, possibly reversing orientation,
preserves the original three-dimensional volume. The verification
uses the true determinant in every chart and needs no reflected
matter field. In particular this gives the half-measure push used
when folding the two spin energies. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

namespace ActualSpatialMetricAtlas

theorem actual_spatial_volume_read_in_writing
    (A : ActualSpatialMetricAtlas M) (p : M) {S : Set M} (Sm : MeasurableSet S)
    (hS : S⊆(A.chart p).source) :
    A.volume S=((MeasureTheory.volume : Measure SpaceModel).withDensity
      (fun y=>ENNReal.ofReal (actualHorizontalChartDensity (A.metric p) y))) ((A.chart p) '' S) := by
  have J := congrArg (fun μ : Measure M=>μ S) (A.volume_read p)
  rw [Measure.restrict_apply Sm,Measure.restrict_apply Sm,inter_eq_self_of_subset_left hS] at J
  rw [J]
  unfold chartVolume
  rw [nullAreaWrittenChartMeasure_apply _ _ _ _ Sm,inter_eq_self_of_subset_left hS]

theorem actual_local_same_metric_isometry_preserves_chart_set_volume
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (p q : M) {S : Set M} (Sm : MeasurableSet S)
    (hS : ∀ x∈S,x∈(A.chart p).source ∧ ρ x∈(A.chart q).source)
    (reg : ∀ x∈S,DifferentiableAt ℝ (A.chart q ∘ ρ ∘ (A.chart p).symm) (A.chart p x))
    (same : ∀ x∈S,A.metric p (A.chart p x)=
      actualNativeSpatialMetricPull (A.metric q) (A.chart q ∘ ρ ∘ (A.chart p).symm) (A.chart p x)) :
    A.volume (ρ '' S)=A.volume S := by
  let e := A.chart p
  let g := A.chart q
  let u := g ∘ ρ ∘ e.symm
  have S₁ : S⊆e.source := fun x xS=>(hS x xS).1
  have S₂ : ρ '' S⊆g.source := by rintro _ ⟨x,hx,rfl⟩; exact (hS x hx).2
  have Tm : MeasurableSet (ρ '' S) := ρ.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr Sm
  rw [A.actual_spatial_volume_read_in_writing p Sm S₁,A.actual_spatial_volume_read_in_writing q Tm S₂]
  have H (x : M) (hx : x∈S) : u (e x)=g (ρ x) := by
    change g (ρ (e.symm (e x)))=g (ρ x)
    rw [e.left_inv (S₁ hx)]
  have im : u '' (e '' S)=g '' (ρ '' S) := by
    rw [Set.image_image,Set.image_image]
    exact image_congr H
  have inj : InjOn u (e '' S) := by
    rintro _ ⟨x,xS,rfl⟩ _ ⟨y,yS,rfl⟩ J
    rw [H x xS,H y yS] at J
    exact congrArg e (ρ.injective (g.injOn (hS x xS).2 (hS y yS).2 J))
  have Je : MeasurableSet (e '' S) := nullArea_regular_image_borel e Sm S₁
  have Jg : MeasurableSet (g '' (ρ '' S)) := nullArea_regular_image_borel g Tm S₂
  rw [←im]
  symm
  refine nullArea_density_transport (MeasureTheory.volume : Measure SpaceModel) (f':=fderiv ℝ u)
    Je (im.symm ▸ Jg) ?_ inj (actualHorizontalChartDensity (A.metric p)) (actualHorizontalChartDensity (A.metric q)) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (reg x hx).hasFDerivAt.hasFDerivWithinAt
  · rintro _ ⟨x,hx,rfl⟩
    have h : 0≤(A.metric q (u (e x))).det := by
      rw [H x hx]
      exact (A.metricPositive q _ (g.map_source (hS x hx).2)).le
    change Real.sqrt (A.metric p (e x)).det=_
    rw [same x hx]
    exact actual_native_spatial_same_volume_density (A.metric q) u (e x) h

theorem actual_global_same_metric_isometry_preserves_true_volume
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M)
    (reg : ∀ p q x,x∈(A.chart p).source→ρ x∈(A.chart q).source→
      DifferentiableAt ℝ (A.chart q ∘ ρ ∘ (A.chart p).symm) (A.chart p x))
    (same : ∀ p q x,x∈(A.chart p).source→ρ x∈(A.chart q).source→
      A.metric p (A.chart p x)=
        actualNativeSpatialMetricPull (A.metric q) (A.chart q ∘ ρ ∘ (A.chart p).symm) (A.chart p x)) :
    MeasurePreserving ρ A.volume A.volume := by
  let U := fun p=>(A.chart p).source∩ρ ⁻¹' (A.chart (ρ p)).source
  have O (p : M) : IsOpen (U p) := (A.chart p).open_source.inter
    ((A.chart (ρ p)).open_source.preimage ρ.continuous)
  have C : univ⊆⋃ p,U p := fun x _=>mem_iUnion.mpr ⟨x,A.memSource x,A.memSource (ρ x)⟩
  obtain ⟨f,fc⟩ := isLindelof_univ.indexed_countable_subcover U O C
  have Vi {S : Set M} (Sm : MeasurableSet S) : A.volume (ρ '' S)=A.volume S := by
    obtain ⟨P,Pm,sub,disj,union⟩ := rayFlux_disjoint_borel_pieces S (U ∘ f) Sm
      (fun n=>(O (f n)).measurableSet) (fun x _=>fc (mem_univ x))
    have V (n : ℕ) : A.volume (ρ '' P n)=A.volume (P n) :=
      A.actual_local_same_metric_isometry_preserves_chart_set_volume ρ (f n) (ρ (f n)) (Pm n)
        (fun x hx=>sub n hx)
        (fun x hx=>reg _ _ _ (sub n hx).1 (sub n hx).2)
        (fun x hx=>same _ _ _ (sub n hx).1 (sub n hx).2)
    have Pi : Pairwise (Disjoint on fun i=>ρ '' P i) := by
      intro i j ij
      apply Set.disjoint_left.mpr
      intro x a b
      rcases a with ⟨u,hu,rfl⟩
      rcases b with ⟨v,hv,e⟩
      have eq : v=u := ρ.injective e
      exact Set.disjoint_left.mp (disj ij) hu (eq ▸ hv)
    have PM (n : ℕ) : MeasurableSet (ρ '' P n) :=
      ρ.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (Pm n)
    calc
      _=A.volume (⋃ n,ρ '' P n) := by rw [←image_iUnion,union]
      _=∑' n,A.volume (ρ '' P n) := measure_iUnion Pi PM
      _=∑' n,A.volume (P n) := tsum_congr V
      _=A.volume S := by rw [←measure_iUnion disj Pm,union]
  refine ⟨ρ.continuous.measurable,?_⟩
  ext S Sm
  rw [Measure.map_apply ρ.continuous.measurable Sm,←Vi (ρ.continuous.measurable Sm),
    ρ.surjective.image_preimage]

theorem actual_global_metric_isometry_pushes_the_same_half_measure
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (W : Set M) (Wm : MeasurableSet W)
    (P : MeasurePreserving ρ A.volume A.volume) :
    MeasurePreserving ρ (A.volume.restrict W) (A.volume.restrict (ρ '' W)) := by
  refine ⟨P.measurable,?_⟩
  ext S Sm
  rw [Measure.map_apply P.measurable Sm,Measure.restrict_apply (P.measurable Sm),Measure.restrict_apply Sm]
  have Tm : MeasurableSet (S∩ρ '' W) :=
    Sm.inter (ρ.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr Wm)
  have V := congrArg (fun μ : Measure M=>μ (S∩ρ '' W)) P.map_eq
  rw [Measure.map_apply P.measurable Tm,Set.preimage_inter,
    Set.preimage_image_eq _ ρ.injective] at V
  exact V

end ActualSpatialMetricAtlas

#print axioms ActualSpatialMetricAtlas.actual_local_same_metric_isometry_preserves_chart_set_volume
#print axioms ActualSpatialMetricAtlas.actual_global_same_metric_isometry_preserves_true_volume
#print axioms ActualSpatialMetricAtlas.actual_global_metric_isometry_pushes_the_same_half_measure
end
end EMClassification.Tod3.SpinClifford