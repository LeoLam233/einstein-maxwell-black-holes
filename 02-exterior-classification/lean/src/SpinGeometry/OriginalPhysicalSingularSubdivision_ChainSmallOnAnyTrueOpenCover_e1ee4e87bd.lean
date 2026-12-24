import C30RSeatSpin.OriginalPhysicalSingularSubdivisionFlagsPayTheSameThreeQuarterPhysicalParameterMesh
import C30RSeatSpin.MeshControl
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.SpecificLimits.Basic

/-! Smallness for the actual ordinary singular chains, measured only
in the parameters of the very same maps. A genuine singular simplex
can map into any topological space, including the old physical compact
core. Each iterated genuinely composed affine simplex lands in one of
the original open cover members. No metric is assumed on that image. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Convexity Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def OriginalNativeIterationIndex (n : ℕ) : ℕ→Type
  | 0 => Unit
  | k+1 => OriginalNativeIterationIndex n k × OriginalNativeSubdivisionFlagIndex n

instance originalNativeIterationIndex_fintype (n k : ℕ) :
    Fintype (OriginalNativeIterationIndex n k) :=
  match k with
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI : Fintype (OriginalNativeIterationIndex n k) := originalNativeIterationIndex_fintype n k
    inferInstanceAs (Fintype (OriginalNativeIterationIndex n k×OriginalNativeSubdivisionFlagIndex n))

def originalNativeIteratedAffineMap (n : ℕ) : (k : ℕ) →
    OriginalNativeIterationIndex n k→C(NativeSimplex n,NativeSimplex n)
  | 0,_=>ContinuousMap.id _
  | k+1,g=>(originalNativeIteratedAffineMap n k g.1).comp
      (originalNativeAffineSimplex (originalNativeSubdivisionFlagVertex n g.2))

variable {n m : ℕ}

theorem the_genuine_iterated_standard_simplex_map_is_still_its_actual_affine_vertex_read
    (k : ℕ) (g : OriginalNativeIterationIndex n k) :
    originalNativeIteratedAffineMap n k g=
      originalNativeAffineSimplex (fun i=>originalNativeIteratedAffineMap n k g (StdSimplex.single i)) := by
  induction k with
  | zero =>
    change ContinuousMap.id _=originalNativeAffineSimplex (fun i : Fin (n+1)=>StdSimplex.single i)
    exact (original_native_affine_simplex_is_identity_for_the_original_standard_vertices _).symm
  | succ k ih =>
    let P := originalNativeIteratedAffineMap n k g.1
    let v := originalNativeSubdivisionFlagVertex n g.2
    change P.comp (originalNativeAffineSimplex v)=
      originalNativeAffineSimplex (fun i=>P (originalNativeAffineSimplex v (StdSimplex.single i)))
    simp only [original_native_affine_simplex_reads_its_own_vertex]
    rw [show P=originalNativeAffineSimplex (fun i=>P (StdSimplex.single i)) from ih g.1]
    exact original_two_affine_reparametrizations_compose_on_the_same_genuine_simplex _ _

theorem original_native_affine_simplex_reads_the_true_weighted_physical_columns
    (v : Fin (m+1)→NativeSimplex n) (x : NativeSimplex m) :
    (originalNativeAffineSimplex v x).weights =
      (originalNativeSimplexPhysicalRead (fun j=>((v j).weights : Fin (n+1)→ℝ)) x) := by
  funext k
  change (x.iConvexComb v).weights k=(∑j,x.weights j • ((v j).weights : Fin (n+1)→ℝ)) k
  have h : (x.iConvexComb v).weights=x.weights.sum (fun i r=>r • (v i).weights) := by
    simp [iConvexComb,Finsupp.sum_mapDomain_index,add_smul]
  have hf := Finsupp.sum_fintype x.weights (fun i (r : ℝ)=>r • (v i).weights)
    (fun i=>zero_smul ℝ (v i).weights)
  rw [h,hf,Finset.sum_apply]
  let L : (Fin (n+1)→₀ℝ)→ₗ[ℝ]ℝ := Finsupp.lapply k
  change L (∑i,x.weights i • (v i).weights)=∑i,L (x.weights i • (v i).weights)
  rw [map_sum]

theorem the_actual_iterated_standard_geometric_subsimplex_has_vertex_mesh_decaying_by_the_true_three_quarters
    (hn : n≤3) (k : ℕ) (g : OriginalNativeIterationIndex n k) (i j : Fin (n+1)) :
    ‖((originalNativeIteratedAffineMap n k g (StdSimplex.single i)).weights : Fin (n+1)→ℝ)-
      ((originalNativeIteratedAffineMap n k g (StdSimplex.single j)).weights : Fin (n+1)→ℝ)‖ ≤ (3/4:ℝ)^k := by
  induction k generalizing i j with
  | zero =>
    let w : NativeSimplex n→Fin (n+1)→ℝ := fun x=>x.weights
    have h₁ : w (StdSimplex.single i)∈range w := mem_range_self _
    have h₂ : w (StdSimplex.single j)∈range w := mem_range_self _
    have h := (Metric.dist_le_diam_of_mem
      (StdSimplex.isBounded_range_toFun_comp_weights (Fin (n+1))) h₁ h₂).trans
      (StdSimplex.diam_range_toFun_comp_weights_subset_closedBall (Fin (n+1)))
    simpa only [originalNativeIteratedAffineMap,ContinuousMap.id_apply,pow_zero,dist_eq_norm] using h
  | succ k h =>
    let P := originalNativeIteratedAffineMap n k g.1
    let v := originalNativeSubdivisionFlagVertex n g.2
    let w (a : Fin (n+1)) : Fin (n+1)→ℝ := (P (StdSimplex.single a)).weights
    have eq (a : Fin (n+1)) :
        ((originalNativeIteratedAffineMap n (k+1) g (StdSimplex.single a)).weights : Fin (n+1)→ℝ)=
          originalNativeSimplexPhysicalRead w (v a) := by
      change ((P (originalNativeAffineSimplex v (StdSimplex.single a))).weights :Fin (n+1)→ℝ)=_
      rw [original_native_affine_simplex_reads_its_own_vertex]
      have pv : P (v a)=originalNativeAffineSimplex (fun j=>P (StdSimplex.single j)) (v a) :=
        DFunLike.congr_fun (the_genuine_iterated_standard_simplex_map_is_still_its_actual_affine_vertex_read k g.1) (v a)
      rw [pv]
      exact original_native_affine_simplex_reads_the_true_weighted_physical_columns _ _
    rw [eq,eq,pow_succ,mul_comm ((3/4:ℝ)^k)]
    exact each_true_genuine_barycentric_subdivision_flag_in_dimension_at_most_three_contracts_its_entire_actual_vertex_mesh
      n hn w ((3/4:ℝ)^k) (by positivity) (h g.1) g.2 i j

theorem the_entire_actual_iterated_subsimplex_lies_in_its_vertex_mesh_radius_around_its_unchanged_first_vertex
    (hn : n≤3) (k : ℕ) (g : OriginalNativeIterationIndex n k) (w : NativeSimplex n) :
    dist ((originalNativeIteratedAffineMap n k g w).weights : Fin (n+1)→ℝ)
      ((originalNativeIteratedAffineMap n k g (StdSimplex.single 0)).weights : Fin (n+1)→ℝ) ≤ (3/4:ℝ)^k := by
  let P := originalNativeIteratedAffineMap n k g
  let p (i : Fin (n+1)) : Fin (n+1)→ℝ := (P (StdSimplex.single i)).weights
  have read : ((P w).weights : Fin (n+1)→ℝ)=evalPoint p w.weights := by
    have r := DFunLike.congr_fun (the_genuine_iterated_standard_simplex_map_is_still_its_actual_affine_vertex_read k g) w
    change P w=originalNativeAffineSimplex (fun i=>P (StdSimplex.single i)) w at r
    rw [r]
    exact original_native_affine_simplex_reads_the_true_weighted_physical_columns _ _
  have hw : (w.weights : Fin (n+1)→ℝ)∈actualSpinClosedBarycentricSimplex (Finset.univ : Finset (Fin (n+1))) :=
    ⟨w.weights_nonneg,w.total_of_fintype,fun i hi=>(hi (Finset.mem_univ i)).elim⟩
  change dist ((P w).weights : Fin (n+1)→ℝ) (p 0)≤_
  rw [read,dist_eq_norm]
  exact point_cost hw (fun i _=>the_actual_iterated_standard_geometric_subsimplex_has_vertex_mesh_decaying_by_the_true_three_quarters hn k g i 0)

section
variable {X : Type*} [TopologicalSpace X]

def originalGenuineSubdivisionIterate (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ℕ→(NativeChain X n→ₗ[ZMod 2]NativeChain X n)
  | 0=>LinearMap.id
  | k+1=>(originalPhysicalSingularSubdivision X n).comp (originalGenuineSubdivisionIterate X n k)

theorem the_actual_iterated_subdivision_of_one_genuine_singular_generator_is_the_sum_of_its_own_composed_flags
    (n k : ℕ) (s : C(NativeSimplex n,X)) :
    originalGenuineSubdivisionIterate X n k (nativeGenerator s)=
      ∑g : OriginalNativeIterationIndex n k,nativeGenerator (s.comp (originalNativeIteratedAffineMap n k g)) := by
  induction k with
  | zero =>
    change nativeGenerator s=∑g:Unit,nativeGenerator (s.comp (originalNativeIteratedAffineMap n 0 g))
    simp [originalNativeIteratedAffineMap]
  | succ k ih =>
    change originalPhysicalSingularSubdivision X n (originalGenuineSubdivisionIterate X n k (nativeGenerator s))=
      ∑g : OriginalNativeIterationIndex n k×OriginalNativeSubdivisionFlagIndex n,
        nativeGenerator (s.comp (originalNativeIteratedAffineMap n (k+1) g))
    rw [ih,map_sum,Fintype.sum_prod_type]
    simp only [originalPhysicalSingularSubdivision_generator,
      the_verified_original_singular_subdivision_is_the_sum_of_the_actual_standard_geometric_flags,
      map_sum,affineChainOnTheSameOriginalSingularMap_generator,originalNativeIteratedAffineMap,ContinuousMap.comp_assoc]

theorem every_original_genuine_low_degree_singular_generator_subdivides_into_actual_small_cover_pieces_for_all_late_iterations
    {I : Type*}
    (U : I→Set X) (opened : ∀i,IsOpen (U i)) (cover : ∀x,∃i,x∈U i)
    (hn : n≤3) (s : C(NativeSimplex n,X)) :
    ∃ N : ℕ,∀k≥N,originalGenuineSubdivisionIterate X n k (nativeGenerator s)∈originalSmallSingularChains U n := by
  classical
  let W : NativeSimplex n→Fin (n+1)→ℝ := fun x=>x.weights
  have hW : IsEmbedding W := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))
  have VEx (i : I) : ∃V : Set (Fin (n+1)→ℝ),IsOpen V ∧ W ⁻¹' V=s ⁻¹' U i := by
    have opened' : @IsOpen _ (TopologicalSpace.induced W inferInstance) (s ⁻¹' U i) := by
      rw [←hW.isInducing.eq_induced]
      exact (opened i).preimage s.continuous
    exact isOpen_induced_iff.mp opened'
  choose V hV using VEx
  have Vcover : range W⊆⋃ i,V i := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩:=cover (s x)
    exact mem_iUnion.mpr ⟨i,show x∈W ⁻¹' V i by rwa [(hV i).2]⟩
  have compact : IsCompact (range W) := isCompact_range hW.continuous
  obtain ⟨δ,δp,l⟩ := lebesgue_number_lemma_of_metric compact (fun i=>(hV i).1) Vcover
  have rate := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(3/4:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rate.eventually (gt_mem_nhds δp))
  refine ⟨N,fun k h=>?_⟩
  rw [the_actual_iterated_subdivision_of_one_genuine_singular_generator_is_the_sum_of_its_own_composed_flags]
  apply Submodule.sum_mem
  intro g _
  let P := originalNativeIteratedAffineMap n k g
  let x₀ := W (P (StdSimplex.single 0))
  obtain ⟨i,hi⟩ := l x₀ ⟨P (StdSimplex.single 0),rfl⟩
  apply Submodule.subset_span
  refine ⟨s.comp P,⟨i,?_⟩,rfl⟩
  rintro _ ⟨x,rfl⟩
  change P x∈s ⁻¹' U i
  rw [←(hV i).2]
  apply hi
  change dist (W (P x)) x₀<δ
  exact (the_entire_actual_iterated_subsimplex_lies_in_its_vertex_mesh_radius_around_its_unchanged_first_vertex
    hn k g x).trans_lt (hN k h)

theorem every_finite_original_mod_two_singular_chain_in_degree_at_most_three_subdivides_small_on_the_actual_open_cover
    {I : Type*} (U : I→Set X) (opened : ∀i,IsOpen (U i)) (cover : ∀x,∃i,x∈U i)
    (hn : n≤3) (z : NativeChain X n) :
    ∃N : ℕ,∀k≥N,originalGenuineSubdivisionIterate X n k z∈originalSmallSingularChains U n := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,fun k _=>by rw [map_zero]; exact (originalSmallSingularChains U n).zero_mem⟩
  | add a b ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨max A B,fun k h=>?_⟩
    rw [map_add]
    exact (originalSmallSingularChains U n).add_mem (hA k (le_trans (le_max_left _ _) h))
      (hB k (le_trans (le_max_right _ _) h))
  | single s c =>
    obtain ⟨N,hN⟩ := every_original_genuine_low_degree_singular_generator_subdivides_into_actual_small_cover_pieces_for_all_late_iterations
      U opened cover hn s
    refine ⟨N,fun k h=>?_⟩
    have e : Finsupp.single s c=c • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [e,map_smul]
    exact (originalSmallSingularChains U n).smul_mem c (hN k h)

end
#print axioms the_actual_iterated_standard_geometric_subsimplex_has_vertex_mesh_decaying_by_the_true_three_quarters
#print axioms every_finite_original_mod_two_singular_chain_in_degree_at_most_three_subdivides_small_on_the_actual_open_cover
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
