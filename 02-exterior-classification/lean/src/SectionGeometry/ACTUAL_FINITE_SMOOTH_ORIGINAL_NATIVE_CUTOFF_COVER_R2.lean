import HORIZON_ACTUAL_SMOOTH_CUTOFF_R2
import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATION_LOCAL_READBACK_PRICE_R3

open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

/-- Genuine compactly supported smooth four-dimensional cutoffs in the
original physical chart windows, not an auxiliary observation postulate. -/
theorem actualS1_original_spacetime_smooth_bump
    (O : Set M) (o : IsOpen O) (x : M) (hx : x∈O) :
    ∃ b : M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ b ∧ HasCompactSupport b ∧
      tsupport b⊆O ∧ (∀ᶠ y in 𝓝 x,b y=1) ∧ ∀ y,b y∈Icc (0:ℝ) 1 := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  obtain ⟨K,kC,kx,kO⟩ := exists_compact_subset o hx
  obtain ⟨b,b1,b0,bI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior STModel
    (n:=(⊤ : ENat)) (isClosed_singleton (x:=x)) (singleton_subset_iff.mpr kx)
  have P : support (b:M→ℝ)⊆K := fun y hy=>by
    by_contra n
    exact hy (b0 y n)
  have T : tsupport (b:M→ℝ)⊆K := closure_minimal P kC.isClosed
  refine ⟨b,b.contMDiff,kC.of_isClosed_subset isClosed_closure T,T.trans kO,?_,bI⟩
  simpa using b1

/-- A finite smooth compact observation cover of an actual physical
compact set, choosing genuine smaller chart rooms around its points.
At every point of the compact set some actual weight attains 1,
which will give a uniform reserve for all native readbacks. -/
theorem actualS1_original_compact_set_has_finite_smooth_native_cutoff_cover
    (K : Set M) (Kc : IsCompact K) (O : M→Set M)
    (Oo : ∀ p,IsOpen (O p)) (pO : ∀ p,p∈O p)
    (Ochart : ∀ p,O p⊆(extChartAt STModel p).source) :
    ∃ N : Finset M,∃ χ : M→M→ℝ,
      (∀ p,ContMDiff STModel 𝓘(ℝ) ∞ (χ p) ∧ HasCompactSupport (χ p) ∧
        tsupport (χ p)⊆O p ∧ ∀ x,χ p x∈Icc (0:ℝ) 1) ∧
      (∀ x∈K,∃ p∈N,χ p x=1) ∧
      Topology.IsClosedEmbedding (fun x : K=>actualS1FiniteCutoffObservation
        (fun p : {p // p∈N}=>χ p.val) (fun p : {p // p∈N}=>extChartAt STModel p.val) x.val) := by
  classical
  choose χ χS χK χO χnear χI using fun p=>actualS1_original_spacetime_smooth_bump (O p) (Oo p) p (pO p)
  let U := fun y=>interior {x|χ y x=1}
  have hu (y : M) : y∈U y := mem_interior_iff_mem_nhds.mpr (χnear y)
  obtain ⟨N,n⟩ := Kc.elim_finite_subcover U (fun _=>isOpen_interior)
    (fun y _=>mem_iUnion.mpr ⟨y,hu y⟩)
  have cover (x : M) (X : x∈K) : ∃ p∈N,χ p x=1 := by
    obtain ⟨y,Y⟩ := mem_iUnion.mp (n X)
    obtain ⟨yN,yU⟩ := mem_iUnion.mp Y
    exact ⟨y,yN,(show x∈{w : M | χ y w=1} from interior_subset yU)⟩
  refine ⟨N,χ,fun p=>⟨χS p,χK p,χO p,χI p⟩,cover,?_⟩
  apply actualS1_same_compact_finite_native_observation_closed_embedding K Kc (fun p=>O p.val)
    (fun p : {p // p∈N}=>χ p.val) (fun p : {p // p∈N}=>extChartAt STModel p.val)
    (fun p=>(χS p.val).continuous)
    (fun p=>(continuousOn_extChartAt p.val).mono (Ochart p.val))
    (fun p=>Oo p.val) (fun p=>χO p.val)
  · intro x X
    obtain ⟨p,P,W⟩ := cover x X
    exact ⟨⟨p,P⟩,by change χ p x≠0; rw [W]; exact one_ne_zero⟩
  · exact fun p x X=>χO p.val (subset_tsupport _ X)
  · exact fun p=>(extChartAt STModel p.val).injOn.mono (Ochart p.val)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_spacetime_smooth_bump
#print axioms EMClassification.Tod4.actualS1_original_compact_set_has_finite_smooth_native_cutoff_cover
