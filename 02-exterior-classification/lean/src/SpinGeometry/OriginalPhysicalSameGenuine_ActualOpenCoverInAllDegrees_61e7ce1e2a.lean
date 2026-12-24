import C30RSeatSpin.OriginalPhysicalSingularSubdivisionMakesEveryActualLowDegreeChainSmallOnAnyTrueOpenCover

/-! Every *actual* finite singular chain admits small iterated barycentric
subdivision in its own physical open cover, now also in the fourth degree
needed for third local orientation and in the higher degrees needed by
the exact relative Mayer–Vietoris diagram.  The same old subdivision of
the same genuine simplices is used; only its parameter mesh varies by
dimension, by the exact factor 1-1/(n+1). -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Convexity Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def originalPhysicalSubdivisionRatio (n : ℕ) : ℝ := 1-1/((n:ℝ)+1)

theorem originalSubdivisionRatio_nonnegative (n : ℕ) : 0≤originalPhysicalSubdivisionRatio n := by
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity : 0<(n:ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem originalSubdivisionRatio_lt_one (n : ℕ) : originalPhysicalSubdivisionRatio n<1 :=
  sub_lt_self _ (div_pos zero_lt_one (by positivity))

section Geometric
variable {I V : Type*} [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem each_same_nested_physical_face_pair_contracts_by_the_actual_degree_ratio
    (p : I→V) (n : ℕ) (s t : Finset I) (s0 : s.Nonempty) (st : s⊆t) (tN : t.card≤n+1)
    (D : ℝ) (D₀ : 0≤D) (size : ∀ i∈t,∀ j∈t,‖p i-p j‖≤D) :
    ‖actualSpinFinitePhysicalMeshBarycenter p t-actualSpinFinitePhysicalMeshBarycenter p s‖≤originalPhysicalSubdivisionRatio n*D := by
  let m := actualSpinFinitePhysicalMeshBarycenter p s
  have T₀ : t.Nonempty := s0.mono st
  have Tp : 0<(t.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr T₀
  have Sp : 1≤(s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr s0
  have tB : (t.card:ℝ)≤(n:ℝ)+1 := by exact_mod_cast tN
  have C (i : I) (hi : i∈t) : ‖p i-m‖≤D := by
    rw [norm_sub_rev]
    exact actual_spin_the_true_average_displacement_of_any_real_face_is_bounded_by_its_vertex_price
      p s s0 (p i) D (fun j hj=>size j (st hj) i hi)
  have zero : ∑ i∈s,(p i-m)=0 := by
    have Q := actual_spin_the_barycenter_minus_a_fixed_point_is_the_true_average_of_its_displacements p s s0 m
    change m-m=(s.card:ℝ)⁻¹ • ∑ i∈s,(p i-m) at Q
    rw [sub_self] at Q
    have S : (s.card:ℝ)≠0 := (zero_lt_one.trans_le Sp).ne'
    have R := congrArg (fun v : V=>(s.card:ℝ) • v) Q
    rwa [smul_zero,smul_smul,mul_inv_cancel₀ S,one_smul,eq_comm] at R
  have read : ∑ i∈t,(p i-m)=∑ i∈t\s,(p i-m) := by
    have H := Finset.sum_sdiff (f:=fun i=>p i-m) st
    rwa [zero,add_zero,eq_comm] at H
  have B : ‖∑ i∈t\s,(p i-m)‖≤((t\s).card:ℝ)*D := by
    calc
      _≤∑ i∈t\s,‖p i-m‖ := norm_sum_le _ _
      _≤∑ _∈t\s,D := Finset.sum_le_sum (fun i hi=>C i (Finset.mem_sdiff.mp hi).1)
      _=_ := by simp [Finset.sum_const,nsmul_eq_mul]
  have cardN : (t\s).card+s.card=t.card := by
    rw [Finset.card_sdiff_of_subset st,Nat.sub_add_cancel (Finset.card_le_card st)]
  have cardR : ((t\s).card:ℝ)+(s.card:ℝ)=(t.card:ℝ) := by exact_mod_cast cardN
  have lower : (1:ℝ)/((n:ℝ)+1)≤(s.card:ℝ)/(t.card:ℝ) :=
    (div_le_div_of_nonneg_left zero_le_one Tp tB).trans
      (div_le_div_of_nonneg_right Sp Tp.le)
  have rel : ((t\s).card:ℝ)/(t.card:ℝ)≤originalPhysicalSubdivisionRatio n := by
    change ((t\s).card:ℝ)/(t.card:ℝ)≤1-1/((n:ℝ)+1)
    rw [show ((t\s).card:ℝ)/(t.card:ℝ)=1-(s.card:ℝ)/(t.card:ℝ) by
      apply (div_eq_iff Tp.ne').2
      rw [sub_mul,one_mul,div_mul_cancel₀ _ Tp.ne']
      linarith only [cardR]]
    exact sub_le_sub_left lower 1
  change ‖actualSpinFinitePhysicalMeshBarycenter p t-m‖≤_
  rw [actual_spin_the_barycenter_minus_a_fixed_point_is_the_true_average_of_its_displacements p t T₀ m,
    read,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Tp)]
  calc
    _≤(t.card:ℝ)⁻¹*(((t\s).card:ℝ)*D) := mul_le_mul_of_nonneg_left B (inv_nonneg.mpr Tp.le)
    _=(((t\s).card:ℝ)/(t.card:ℝ))*D := by rw [div_eq_mul_inv];ring
    _≤_ := mul_le_mul_of_nonneg_right rel D₀

end Geometric

section Flags
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem each_true_genuine_barycentric_subdivision_flag_contracts_its_entire_actual_vertex_mesh_at_its_actual_degree
    (n : ℕ) (p : Fin (n+1)→V) (D : ℝ) (d₀ : 0≤D)
    (s : ∀ i j,‖p i-p j‖≤D)
    (g : OriginalNativeSubdivisionFlagIndex n) (i j : Fin (n+1)) :
    ‖originalNativeSimplexPhysicalRead p (originalNativeSubdivisionFlagVertex n g i)-
      originalNativeSimplexPhysicalRead p (originalNativeSubdivisionFlagVertex n g j)‖≤originalPhysicalSubdivisionRatio n*D := by
  let S := originalNativeSubdivisionFlagFace n g i
  let T := originalNativeSubdivisionFlagFace n g j
  have card (a : Finset (Fin (n+1))) : a.card≤n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ a
  rw [the_vertices_of_the_actual_subdivision_flag_are_the_barycenters_of_its_own_nested_faces,
    the_vertices_of_the_actual_subdivision_flag_are_the_barycenters_of_its_own_nested_faces,
    original_native_mean_vertex_is_the_actual_average_physical_read,original_native_mean_vertex_is_the_actual_average_physical_read]
  change ‖actualSpinFinitePhysicalMeshBarycenter p S-actualSpinFinitePhysicalMeshBarycenter p T‖≤_
  rcases two_faces_of_one_actual_standard_flag_are_nested n g i j with h|h
  · rw [norm_sub_rev]
    exact each_same_nested_physical_face_pair_contracts_by_the_actual_degree_ratio p n S T
      (the_actual_standard_flag_faces_are_all_nonempty _ _ _) h (card T) D d₀ (fun a _ b _=>s a b)
  · exact each_same_nested_physical_face_pair_contracts_by_the_actual_degree_ratio p n T S
      (the_actual_standard_flag_faces_are_all_nonempty _ _ _) h (card S) D d₀ (fun a _ b _=>s a b)

end Flags

variable {n : ℕ}

theorem the_actual_iterated_standard_geometric_subsimplex_has_its_actual_degree_mesh
    (k : ℕ) (g : OriginalNativeIterationIndex n k) (i j : Fin (n+1)) :
    ‖((originalNativeIteratedAffineMap n k g (StdSimplex.single i)).weights : Fin (n+1)→ℝ)-
      ((originalNativeIteratedAffineMap n k g (StdSimplex.single j)).weights : Fin (n+1)→ℝ)‖ ≤ (originalPhysicalSubdivisionRatio n)^k := by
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
    rw [eq,eq,pow_succ,mul_comm ((originalPhysicalSubdivisionRatio n)^k)]
    exact each_true_genuine_barycentric_subdivision_flag_contracts_its_entire_actual_vertex_mesh_at_its_actual_degree
      n w ((originalPhysicalSubdivisionRatio n)^k) (pow_nonneg (originalSubdivisionRatio_nonnegative n) k) (h g.1) g.2 i j

theorem the_entire_actual_iterated_subsimplex_stays_in_its_actual_degree_mesh
    (k : ℕ) (g : OriginalNativeIterationIndex n k) (w : NativeSimplex n) :
    dist ((originalNativeIteratedAffineMap n k g w).weights : Fin (n+1)→ℝ)
      ((originalNativeIteratedAffineMap n k g (StdSimplex.single 0)).weights : Fin (n+1)→ℝ) ≤ (originalPhysicalSubdivisionRatio n)^k := by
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
  exact point_cost hw (fun i _=>the_actual_iterated_standard_geometric_subsimplex_has_its_actual_degree_mesh k g i 0)

section Chains
variable {X : Type*} [TopologicalSpace X]

theorem every_original_genuine_singular_generator_of_any_degree_subdivides_into_actual_small_cover_pieces_for_all_late_iterations
    {I : Type*}
    (U : I→Set X) (opened : ∀i,IsOpen (U i)) (cover : ∀x,∃i,x∈U i)
    (s : C(NativeSimplex n,X)) :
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
  have rate := tendsto_pow_atTop_nhds_zero_of_lt_one (originalSubdivisionRatio_nonnegative n) (originalSubdivisionRatio_lt_one n)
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
  exact (the_entire_actual_iterated_subsimplex_stays_in_its_actual_degree_mesh
    k g x).trans_lt (hN k h)

theorem every_finite_original_mod_two_singular_chain_of_any_degree_subdivides_small_on_the_actual_open_cover
    {I : Type*} (U : I→Set X) (opened : ∀i,IsOpen (U i)) (cover : ∀x,∃i,x∈U i)
    (z : NativeChain X n) :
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
    obtain ⟨N,hN⟩ := every_original_genuine_singular_generator_of_any_degree_subdivides_into_actual_small_cover_pieces_for_all_late_iterations
      U opened cover s
    refine ⟨N,fun k h=>?_⟩
    have e : Finsupp.single s c=c • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [e,map_smul]
    exact (originalSmallSingularChains U n).smul_mem c (hN k h)

end Chains

#print axioms each_true_genuine_barycentric_subdivision_flag_contracts_its_entire_actual_vertex_mesh_at_its_actual_degree
#print axioms every_finite_original_mod_two_singular_chain_of_any_degree_subdivides_small_on_the_actual_open_cover
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
