import TOD4_GRAPH_ACTUAL_FILLING_SQUARE_PARTITION_FLOOR_R4
import integration_tod3.SpinActualSpatialVolumeAtlas

/-! Choose an actual positive partition chart and a compact
buffer independently of all completed heights. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

theorem actualFilling_same_partition_chart_has_quantitative_compact_buffer
    (A : ActualSpatialMetricAtlas B) (p : ι→B) (β : ι→B→ℝ) (βC : ∀ j,Continuous (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source) (one : ∀ y,∑ j,(β j y)^2=1)
    (x : B) :
    ∃ (δ : ℝ),0<δ ∧ ∃ (k : ι) (O : Opens SpaceModel) (K : Set B),
      x∈(A.chart (p k)).source ∧ IsCompact K ∧ K.Nonempty ∧
      K⊆(A.chart (p k)).source ∧ (O:Set SpaceModel)⊆(A.chart (p k)) '' K ∧
      A.chart (p k) x∈O ∧ ∀ y∈O,δ≤|β k ((A.chart (p k)).symm y)| := by
  classical
  obtain ⟨δ,δ₀,F⟩ := actualFilling_square_partition_uniform_nonzero β βC one
  obtain ⟨k,P⟩ := F x
  let e := A.chart (p k)
  let b := β k ∘ e.symm
  have nz : β k x≠0 := abs_pos.mp (δ₀.trans_le P.self_of_nhds)
  have xs : x∈e.source := βS k (subset_tsupport _ nz)
  have xt := e.map_source xs
  have v : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have C := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds xt)
    change Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) at C
    rwa [e.left_inv xs] at C
  have PP : ∀ᶠ y in 𝓝 x,δ≤|β k y| := P
  have bn : ∀ᶠ y in 𝓝 (e x),δ≤|b y| := v.eventually PP
  have ns : {y : SpaceModel|y∈e.target ∧ δ≤|b y|}∈𝓝 (e x) :=
    (e.open_target.eventually_mem xt).and bn
  obtain ⟨r,r₀,rs⟩ := Metric.mem_nhds_iff.mp ns
  let K0 := closedBall (e x) (r/2)
  let K := e.symm '' K0
  let O : Opens SpaceModel := ⟨ball (e x) (r/2),isOpen_ball⟩
  have B0 : K0⊆ball (e x) r := fun y hy=>lt_of_le_of_lt hy (half_lt_self r₀)
  have kt : K0⊆e.target := fun y hy=>(rs (B0 hy)).1
  have Kc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono kt)
  have Kn : K.Nonempty := ⟨e.symm (e x),e x,mem_closedBall_self (half_pos r₀).le,rfl⟩
  have Ks : K⊆e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (kt hy)
  have so : (O:Set SpaceModel)⊆K0 := ball_subset_closedBall
  have oi : (O:Set SpaceModel)⊆e '' K := by
    intro y hy
    exact ⟨e.symm y,⟨y,so hy,rfl⟩,e.right_inv (kt (so hy))⟩
  exact ⟨δ,δ₀,k,O,K,xs,Kc,Kn,Ks,oi,mem_ball_self (half_pos r₀),fun y hy=>(rs (B0 (so hy))).2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_partition_chart_has_quantitative_compact_buffer