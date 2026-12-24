import TOD4_TOD5_S1_ACTUAL_EACH_ACTUAL_FIRST_ATLAS_ROOM_PRODUCES_ONE_LABELLED_SMOOTH_CLOCK_PRODUCT_AND_THE_SAME_PHYSICAL_JET
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A positive multiple of the physical original observer
has the same future timelike direction after writing it in
that exact native physical chart. -/
theorem ClassificationInput.actualS1_true_original_positive_clock_normalization_preserves_future_timelikeness_in_the_same_native_chart
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p x : M) (X : x∈(extChartAt STModel p).source)
    (F : FutureTimelike H.g H.timeDirection x (V x)) (c : ℝ) (P : 0<c) :
    let z := extChartAt STModel p x
    ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) z (c•writtenTime V p z) := by
  intro z
  have wr : writtenTime V p z=chartForward p x (V x) := by
    let e := extChartAt STModel p
    change chartForward p (e.symm (e x)) (V (e.symm (e x)))=_
    rw [e.left_inv X]
  have D : chartBackward p x (c•writtenTime V p z)=c•V x := by
    rw [wr,map_smul,chartBackward_forward p x X]
  constructor
  · rw [chartB_read_at_source H.g p x X,D]
    simpa only [map_smul,_root_.smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg P
      (mul_neg_of_pos_of_neg P F.1)
  · rw [chartB_read_time H.g H.timeDirection p x X,D]
    simpa only [map_smul,_root_.smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg P F.2

set_option maxHeartbeats 1900000 in
/-- The true normalized equation on the lifted product gives
its physically written time column, not a different tangent
with the same clock. Positivity of the true normalization is
paid by the original half-margin in the same atlas room. -/
theorem ClassificationInput.actualS1_actual_first_native_room_and_its_same_product_pay_the_genuine_future_written_time_column
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (τ : X→ℝ) (V : (y : M)→TVec y)
    (A : OpenPartialHomeomorph X M) (p : M) (U : Set X)
    (Uo : IsOpen U) (US : U⊆A.source) (read : EqOn π A A.source)
    (src : MapsTo π U (extChartAt STModel p).source)
    (τS : ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘A.symm) (A '' U))
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (fut : ∀ x∈U,FutureTimelike H.g H.timeDirection (π x) (V (π x)))
    (x₀ : X) (X₀ : x₀∈U)
    (N : ActualS1PhysicalTemporalNativeRoom π τ V) (Np : N.p=p) (NA : N.A=A)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (E : ℝ×SpaceModel→SpaceTimeModel) (a : ℝ) (y : SpaceModel)
    (C : (a,y)∈F.source) (center : F (a,y)=x₀)
    (Fread : ∀ q∈F.source,E q=(extChartAt STModel p) (π (F q)))
    (ode : N.readsArc (fun s=>F (s,y)) a) :
    let e := extChartAt STModel p
    let z := e (π x₀)
    let g := coordTensor H.g p
    let w := writtenTime V p
    let b := H.actualS1AuxiliaryWrittenMetric V p
    (∀ x∈U,∀ u : SpaceTimeModel,chartB b (e (π x)) u u=1 →
      chartB g (e (π x)) u u≤0→chartB g (e (π x)) u (w (e (π x)))≤0→
      (1/2:ℝ)≤fderiv ℝ (τ∘A.symm∘e.symm) (e (π x)) u) →
    ∃ v,HasDerivAt (fun t=>E (t,y)) v a ∧
      ChartTimelike g (writtenTime H.timeDirection p) z v := by
  intro e z g w b margin
  obtain ⟨B,r,φ,_,X,_,r₀,_,zero,run⟩ :=
    H.actualS1_true_original_temporal_window_constructs_its_own_physical_vertical
      π τ V A p U Uo US read src τS VS fut x₀ X₀ margin
  let c := (fderiv ℝ (τ∘A.symm∘e.symm) z (w z))⁻¹
  have cp : 0<c := by
    have P := (run x₀ X 0 ⟨neg_nonpos.mpr r₀.le,r₀.le⟩).2.2.1
    rwa [zero x₀ X] at P
  have deriv := ode.2
  change HasDerivAt ((extChartAt STModel N.p)∘π∘fun s=>F (s,y))
    (actualS1NativeTemporalVelocity τ V N.A N.p ((extChartAt STModel N.p) (π (F (a,y))))) a at deriv
  rw [Np,NA,center] at deriv
  have D : HasDerivAt (e∘π∘fun t=>F (t,y)) (c•w z) a := deriv
  have near : ∀ᶠ t in 𝓝 a,(t,y)∈F.source :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (F.open_source.mem_nhds C)
  exact ⟨c•w z,D.congr_of_eventuallyEq (near.mono fun t T=>Fread (t,y) T),
    H.actualS1_true_original_positive_clock_normalization_preserves_future_timelikeness_in_the_same_native_chart
      V p (π x₀) (src X₀) (fut x₀ X₀) c cp⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_original_positive_clock_normalization_preserves_future_timelikeness_in_the_same_native_chart
#print axioms EMClassification.ClassificationInput.actualS1_actual_first_native_room_and_its_same_product_pay_the_genuine_future_written_time_column

