import NULL_AREA_ACTUAL_VOLUME_GLOBAL
import NULL_AREA_WRITTEN_ISOMETRY_DENSITY

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Stationarity preserves the genuine spacetime measure on a piece
seen by actual charts on both ends, proved by physical written
stationary isometry and Jacobian. -/
theorem actualLorentzVolume_stationary_piece (t : ℝ) (p q : M)
    {A : Set M} (hA : MeasurableSet A) (hAp : A ⊆ (extChartAt STModel p).source)
    (hAq : MapsTo (H.flow.eval t) A (extChartAt STModel q).source) :
    H.actualLorentzVolume (H.flow.eval t '' A) = H.actualLorentzVolume A := by
  let e : OpenPartialHomeomorph M SpaceTimeModel := nullAreaRealExtOpenChart p
  let f : OpenPartialHomeomorph M SpaceTimeModel := nullAreaRealExtOpenChart q
  let A' := H.flow.eval t '' A
  have hA'm : MeasurableSet A' := (H.actualStationaryHomeomorph t).toMeasurableEquiv.measurableSet_image.mpr hA
  have hA'q : A' ⊆ f.source := fun _ ⟨x,hx,he⟩ => he ▸ hAq hx
  have hp := congrArg (fun μ : Measure M => μ A) (H.actualLorentzVolume_read p)
  have hq := congrArg (fun μ : Measure M => μ A') (H.actualLorentzVolume_read q)
  have hq' : A' ⊆ (extChartAt STModel q).source := hA'q
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,inter_eq_self_of_subset_left hAp] at hp
  rw [Measure.restrict_apply hA'm,Measure.restrict_apply hA'm,inter_eq_self_of_subset_left hq'] at hq
  rw [hp,hq]
  rw [actualLorentzChartVolume,actualLorentzChartVolume,
    nullAreaWrittenChartMeasure_apply _ _ _ _ hA,nullAreaWrittenChartMeasure_apply _ _ _ _ hA'm,
    inter_eq_self_of_subset_left (show A ⊆ e.source from hAp),
    inter_eq_self_of_subset_left hA'q]
  let T := H.stationWrite t p q
  let J := fderiv ℝ T
  have ht (x : M) (hx : x ∈ A) : T (e x) = f (H.flow.eval t x) := by
    change H.stationWrite t p q (extChartAt STModel p x) = _
    unfold stationWrite
    simp only [Function.comp_apply,(extChartAt STModel p).left_inv (hAp hx)]
    rfl
  have him : T '' (e '' A) = f '' A' := by
    rw [image_image,image_image]
    exact image_congr (fun x hx => ht x hx)
  have hin : InjOn T (e '' A) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [ht x hx,ht y hy] at he
    have hh := f.injOn (hAq hx) (hAq hy) he
    exact congrArg e ((H.actualStationaryHomeomorph t).injective hh)
  change (_ : Measure SpaceTimeModel) (f '' A') = (_ : Measure SpaceTimeModel) (e '' A)
  rw [← him]
  symm
  refine nullArea_density_transport volume (f':=J)
    (nullArea_regular_image_borel e hA hAp)
    (him.symm ▸ nullArea_regular_image_borel f hA'm hA'q) ?_ hin _ _ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hxT := (extChartAt STModel p).map_source (hAp hx)
    have hx' : H.flow.eval t ((extChartAt STModel p).symm (e x)) ∈
        (extChartAt STModel q).source := by
      change H.flow.eval t ((extChartAt STModel p).symm (extChartAt STModel p x)) ∈ _
      rw [(extChartAt STModel p).left_inv (hAp hx)]
      exact hAq hx
    exact ((H.stationWrite_isometry t p q hxT hx').smooth.differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
  · rintro _ ⟨x,hx,rfl⟩
    have hxT := (extChartAt STModel p).map_source (hAp hx)
    have hx' : H.flow.eval t ((extChartAt STModel p).symm (e x)) ∈
        (extChartAt STModel q).source := by
      change H.flow.eval t ((extChartAt STModel p).symm (extChartAt STModel p x)) ∈ _
      rw [(extChartAt STModel p).left_inv (hAp hx)]
      exact hAq hx
    exact chartVolume_writtenIsometry (H.stationWrite_isometry t p q hxT hx')

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_stationary_piece
