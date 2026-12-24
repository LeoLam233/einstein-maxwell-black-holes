import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_CHART_LINEAR_LOAD_DEFINITION

/-! A fixed physical height determines its physical load. The
charts cover real base points, and the positive measure density
cancels only after evaluating the two equations at that point. -/
namespace EMClassification.Tod4
open Set Function TopologicalSpace Metric Matrix
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]

theorem actualFilling_same_height_written_equation_has_unique_load
    (T : ActualFillingHolderAtlas B ι)
    (A : ι→SpaceModel→Matrix Ix3 Ix3 ℝ) (b : ι→Ix3→SpaceModel→ℝ) (ρ : ι→SpaceModel→ℝ)
    (ρpos : ∀ i y,y∈interior (T.core i)→0<ρ i y)
    (u f g : B→ᵇℝ)
    (F : ActualFillingSameChartLinearLoad T A b ρ u f)
    (G : ActualFillingSameChartLinearLoad T A b ρ u g) :
    ∀ x,f x=g x := by
  intro x
  obtain ⟨i,ix,iy⟩ := T.cover x
  let y := T.chart i x
  let v := u∘(T.chart i).symm
  have E := (F i y iy).symm.trans (G i y iy)
  change actualGraphDriftCorrectedLoad (fun z=>ρ i z*f ((T.chart i).symm z)) (b i) v y=
    actualGraphDriftCorrectedLoad (fun z=>ρ i z*g ((T.chart i).symm z)) (b i) v y at E
  unfold actualGraphDriftCorrectedLoad at E
  change ρ i y*f ((T.chart i).symm (T.chart i x))-_=
    ρ i y*g ((T.chart i).symm (T.chart i x))-_ at E
  rw [(T.chart i).left_inv ix,sub_left_inj] at E
  exact mul_left_cancel₀ (ρpos i y iy).ne' E

theorem actualFilling_operator_surjective_of_native_equation_unique
    {X Y : Type*} (L : X→Y) (E : X→Y→Prop)
    (H : ∀ u,E u (L u)) (produce : ∀ f,∃ u,E u f)
    (unique : ∀ u f g,E u f→E u g→f=g) : Surjective L := by
  intro f
  obtain ⟨u,h⟩ := produce f
  exact ⟨u,unique u (L u) f (H u) h⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_height_written_equation_has_unique_load
#print axioms EMClassification.Tod4.actualFilling_operator_surjective_of_native_equation_unique