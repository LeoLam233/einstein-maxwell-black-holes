import TOD4_S1_ACTUAL_FINITE_SMOOTH_ORIGINAL_NATIVE_CUTOFF_COVER_R2

open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

/-- Use only centers in the actual compact auxiliary comparison
region. No choice of a future comparison field or clock outside
that region is needed even to build the finite observation. -/
theorem actualS1_original_compact_has_finite_native_observation_with_centers_inside
    (K : Set M) (Kc : IsCompact K) (O : K→Set M)
    (Oo : ∀ p,IsOpen (O p)) (pO : ∀ p,p.val∈O p)
    (Ochart : ∀ p,O p⊆(extChartAt STModel p.val).source) :
    ∃ N : Finset K,
    ∃ χ : {p // p∈N}→M→ℝ,
      (∀ p,ContMDiff STModel 𝓘(ℝ) ∞ (χ p) ∧ HasCompactSupport (χ p) ∧
        tsupport (χ p)⊆O p.val ∧ ∀ x,χ p x∈Icc (0:ℝ) 1) ∧
      (∀ x∈K,∃ p,χ p x=1) ∧
      Topology.IsClosedEmbedding (fun x : K=>actualS1FiniteCutoffObservation
        χ (fun p=>extChartAt STModel p.val.val) x.val) := by
  classical
  choose χ χS χK χO χnear χI using
    fun p : K=>actualS1_original_spacetime_smooth_bump (O p) (Oo p) p.val (pO p)
  let U := fun y : K=>interior {x : M | χ y x=1}
  have hu (y : K) : y.val∈U y := mem_interior_iff_mem_nhds.mpr (χnear y)
  obtain ⟨N,n⟩ := Kc.elim_finite_subcover U (fun _=>isOpen_interior)
    (fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,hu ⟨y,hy⟩⟩)
  have cover (x : M) (X : x∈K) : ∃ p : {p // p∈N},χ p.val x=1 := by
    obtain ⟨y,Y⟩ := mem_iUnion.mp (n X)
    obtain ⟨yN,yU⟩ := mem_iUnion.mp Y
    refine ⟨⟨y,yN⟩,?_⟩
    exact (show x∈{w : M | χ y w=1} from interior_subset yU)
  refine ⟨N,fun p=>χ p.val,fun p=>⟨χS p.val,χK p.val,χO p.val,χI p.val⟩,cover,?_⟩
  apply actualS1_same_compact_finite_native_observation_closed_embedding K Kc (fun p=>O p.val)
    (fun p : {p // p∈N}=>χ p.val) (fun p : {p // p∈N}=>extChartAt STModel p.val.val)
    (fun p=>(χS p.val).continuous)
    (fun p=>(continuousOn_extChartAt p.val.val).mono (Ochart p.val))
    (fun p=>Oo p.val) (fun p=>χO p.val)
  · intro x X
    obtain ⟨p,W⟩ := cover x X
    exact ⟨p,by rw [W]; exact one_ne_zero⟩
  · exact fun p x X=>χO p.val (subset_tsupport _ X)
  · exact fun p=>(extChartAt STModel p.val.val).injOn.mono (Ochart p.val)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_compact_has_finite_native_observation_with_centers_inside

