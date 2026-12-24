import TOD4_TOD5_S1_ACTUAL_THE_TRUE_PHYSICAL_PRODUCT_AT_ANY_NATIVE_CLOCK_RESTARTS_THE_SAME_ORIGINAL_LARGE_TUBE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2150000 in
/-- Bidirectional read of the ordinary clock comparison on a
genuine narrow receiving rectangle: the order is paid by the
original long native flow between the actual labels. -/
theorem ClassificationInput.actualS1_a_buffered_true_receiving_rectangle_compares_all_its_physical_vertical_heights_inside_the_one_original_long_clock
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (z : M)→TVec z)
    (B : Set X) (b : ℝ) (b₀ : 0<b) (Φ : X×ℝ→X) (LC : ContinuousOn Φ (B×ˢIcc (-b) b))
    (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)
    (order : ∀ x∈B,∀ t∈Icc (-b) b,0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))
    (F : OpenPartialHomeomorph (ℝ×Y) X) (N : ActualS1PhysicalTemporalNativeRoom π τ V)
    (l h : ℝ) (W : Set Y) (src : Ioo l h×ˢ W⊆F.source)
    (room : MapsTo F (Ioo l h×ˢ W) B)
    (width : h-l≤b)
    (ode : ∀ t∈Ioo l h,∀ y∈W,N.readsArc (fun s=>F (s,y)) t) :
    ∀ y∈W,∀ t∈Ioo l h,∀ s∈Ioo l h,t<s →
      Φ (F (t,y),s-t)=F (s,y) ∧ Chronological H.g H.timeDirection (π (F (t,y))) (π (F (s,y))) := by
  intro y Y t T s S ts
  have FC : ContinuousOn (fun q=>F (q,y)) (Ioo l h) :=
    F.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ Q=>src ⟨Q,Y⟩)
  have ta : t+(s-t)=s := by ring
  have st : s-t∈Ioo (-b) b :=
    ⟨by linarith only [b₀,ts],by linarith only [S.2,T.1,width]⟩
  obtain ⟨G,O⟩ := H.actualS1_true_native_product_restarts_its_original_long_vertical_from_any_own_physical_clock
    π πC τ V B b b₀ Φ LC zero native order N (fun q=>F (q,y)) l h FC
    (fun q Q=>ode q Q y Y) t (s-t) T (ta.symm ▸ S) st (room ⟨T,Y⟩)
  rw [ta] at G O
  exact ⟨G,O (sub_pos.mpr ts)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_a_buffered_true_receiving_rectangle_compares_all_its_physical_vertical_heights_inside_the_one_original_long_clock
