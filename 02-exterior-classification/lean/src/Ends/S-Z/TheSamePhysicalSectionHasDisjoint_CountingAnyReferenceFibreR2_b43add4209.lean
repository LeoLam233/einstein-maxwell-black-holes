import C30RSeatEndsOriginalSourceRosterAtTheTrueCore
import TOD6_HORIZON_ACTUAL_SEPARATED_CANONICAL_INTERIOR_HOMEOMORPH
import TOD4_TOD5_S1_ACTUAL_EVERY_OPEN_ORIGINAL_LABEL_NEIGHBOURHOOD_CONTAINS_A_TRUE_PERSISTENT_BRANCH_WINDOW_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff

namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section

private theorem separateTrueCompactMarks {Z I : Type*} [TopologicalSpace Z] [T2Space Z]
    [Finite I] (K : I → Set Z) (kc : ∀ i, IsCompact (K i))
    (apart : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ W : I → Set Z, (∀ i, IsOpen (W i) ∧ K i ⊆ W i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  classical
  have pair (i j : I) : ∃ U V : Set Z, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧
      K j ⊆ V ∧ (i ≠ j → Disjoint U V) := by
    by_cases same : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
          fun ne => (ne same).elim⟩
    let D : Set (Z × Z) := {z | z.1 ≠ z.2}
    have od : IsOpen D :=
      (isClosed_eq (continuous_fst : Continuous (Prod.fst : Z × Z → Z))
          continuous_snd).isOpen_compl
    have included : (K i) ×ˢ (K j) ⊆ D := by
      rintro ⟨p,q⟩ ⟨hp,hq⟩ eq
      exact Set.disjoint_left.mp (apart same) hp (eq.symm ▸ hq)
    obtain ⟨U,V,uo,vo,iu,jv,within⟩ := generalized_tube_lemma (kc i) (kc j) od included
    exact ⟨U,V,uo,vo,iu,jv,fun _ => Set.disjoint_left.mpr
      (fun {z} zu zv => (within (show (z,z) ∈ U ×ˢ V from ⟨zu,zv⟩)) rfl)⟩
  choose U V uo vo iu jv apartUV using pair
  let W := fun i : I => (⋂ j, U i j) ∩ (⋂ j, V j i)
  refine ⟨W,fun i => ⟨(isOpen_iInter_of_finite (uo i)).inter
      (isOpen_iInter_of_finite (fun j => vo j i)),?_⟩,?_⟩
  · intro z hz
    exact ⟨mem_iInter.mpr (fun j => iu i j hz), mem_iInter.mpr (fun j => jv j i hz)⟩
  · intro i j neq
    apply Set.disjoint_left.mpr
    intro z zi zj
    exact Set.disjoint_left.mp (apartUV i j neq)
      (mem_iInter.mp zi.1 j) (mem_iInter.mp zj.2 i)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Source label ownership before doing any degree count. The opens lie in
the actual separated completion and their pullbacks lie in S₁. In particular
there is no circular hypothesis that the projected bᵢ are disjoint. The core
is obtained from the true closed separated remainder, after restricting the
physical collars to the chosen label neighborhoods, for EVERY choice of small
radius at EACH original component. -/
theorem the_real_original_marked_section_and_its_native_packets_produce_disjoint_open_label_ownership_of_all_deep_source_points_with_one_compact_projected_remainder
    {H : ClassificationInput (M := M) (S := S)} (R : OriginalC30RSignedDegreeSection H)
    (D : ∀ c : edgeComponents R.sectionSet, PhysicalReferenceForOneOriginalMark R c) :
    let Z := ActualS1OriginalLabel H
    let B := fun (x:M) (hx:x ∈ H.outside) =>
      Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure hx))
    let ι := originalActualExteriorCanonicalInterior H.outside B
    let E := edgeComponents R.sectionSet
    ∃ W : E → Set Z, (∀c, IsOpen (W c) ∧ ∀ l ∈ c.val, l.val ∈ W c) ∧
      Pairwise (fun c d => Disjoint (W c) (W d)) ∧
      (∀c, IsOpen ((fun x : R.sectionSet => ι x.val) ⁻¹' W c)) ∧
      Pairwise (fun c d => Disjoint ((fun x : R.sectionSet => ι x.val) ⁻¹' W c)
        ((fun x : R.sectionSet => ι x.val) ⁻¹' W d)) ∧
      ∀ (r : E → ℝ), (∀ c, 0 < r c) →
      ∀ (rim : Set (OrbitSpace H.flow H.outside)), IsCompact rim →
        let served := fun c : E => ((D c).g '' {z | z.1.val < r c ∧ z.1.val < (D c).use}) ∩
          (ι ⁻¹' W c)
        let remote := (Subtype.val : H.outside → M) ⁻¹' endTail H.selectedEnd.ι R.R
        let G₀ := R.sectionSet \ (remote ∪ ⋃ c, served c)
        IsCompact (closure (actualS1OriginalInteriorLabels H G₀)) ∧
          (∀ l ∈ closure (actualS1OriginalInteriorLabels H G₀), l.point ∈ H.outside) ∧
          ∃ K : Set (OrbitSpace H.flow H.outside), IsCompact K ∧ rim ⊆ K ∧
            H.actualOrbitProjection '' G₀ ⊆ K ∧
            ∀ x ∈ R.sectionSet, H.actualOrbitProjection x ∉ K →
              x ∈ remote ∨ ∃ c, x ∈ served c := by
  classical
  intro Z B ι E
  letI : T2Space Z := H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts := H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI : Finite E := parts.1.to_subtype
  let C := fun c : E => (Subtype.val : edgeOf R.sectionSet → Z) '' c.val
  have compact (c : E) : IsCompact (C c) := by
    obtain ⟨l,eq⟩ := c.property
    exact ((eq ▸ (parts.2.1 l).2.1 : IsCompact c.val)).image continuous_subtype_val
  have disj : Pairwise fun c d : E => Disjoint (C c) (C d) := by
    intro c d ne
    obtain ⟨l,lc⟩ := c.property
    obtain ⟨m,md⟩ := d.property
    have dif : connectedComponent l ≠ connectedComponent m :=
      fun eq => ne (Subtype.ext (lc.symm.trans (eq.trans md)))
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨z,hz,eq⟩
    have ez : z=p := Subtype.ext eq
    subst z
    exact Set.disjoint_left.mp (parts.2.2.1 l m dif) (lc.symm ▸ hp) (md.symm ▸ hz)
  obtain ⟨W,w,sep⟩ := separateTrueCompactMarks C compact disj
  have incl (c : E) (l : edgeOf R.sectionSet) (hl : l ∈ c.val) : l.val ∈ W c :=
    (w c).2 ⟨l,hl,rfl⟩
  have con : Continuous ι := original_actual_canonical_interior_continuous H.outside B
  refine ⟨W,fun c => ⟨(w c).1,incl c⟩,sep,
    fun c => (w c).1.preimage (con.comp continuous_subtype_val),?_,?_⟩
  · intro c d neq
    exact Set.disjoint_left.mpr (fun {_} hc hd => Set.disjoint_left.mp (sep neq) hc hd)
  · intro r rp rim rc served remote G₀
    apply the_true_separated_compact_remainder_of_the_one_original_section_and_local_positive_source_coverage_of_its_marks_produce_a_genuine_quotient_compact_core_for_counting R served _ rim rc
    intro l
    let c : E := ⟨connectedComponent l,mem_range_self l⟩
    let y : ↥c.val := ⟨l,mem_connectedComponent⟩
    filter_upwards [(D c).labelCoverage y (r c) (rp c),
      (w c).1.mem_nhds (incl c l y.property)] with k cover kW
    intro p eq hS
    obtain ⟨z,zr,zu,gz⟩ := cover p eq hS
    have kp : k.point ∈ H.outside := eq.symm ▸ p.property
    have ek : k = ι p := by
      apply original_exterior_side_germs_eq_on_point_and_filter
      · exact eq
      · change k.germ = 𝓝 p.val
        rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside k kp,eq]
    exact ⟨c,⟨z,⟨zr,zu⟩,gz⟩,(show ι p ∈ W c by simpa only [←ek] using kW)⟩

/-- An interior point has a canonical label. An ambient limit alone does
not remember which separated edge it approaches. Staying eventually in
one representative of the ORIGINAL side gives precisely that label,
even when the other label projects to the same spacetime point. -/
theorem the_actual_canonical_interior_mark_converges_to_the_specified_original_edge_germ_when_its_true_points_remain_in_the_same_physical_side
    {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))
    (B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
    {X:Type*}(F:Filter X)(u:X→H.outside)(l:ActualS1OriginalLabel H)(V:Set M)
    (germ:l.germ=𝓝[V] l.point)(ambient:Tendsto (fun x=>(u x).val) F (𝓝 l.point))
    (side:∀ᶠ x in F,(u x).val∈V):
    Tendsto (fun x=>originalActualExteriorCanonicalInterior H.outside B (u x)) F (𝓝 l):=by
  have approach:Tendsto (fun x=>(u x).val) F l.germ:=by
    rw [germ]
    exact tendsto_nhdsWithin_iff.mpr ⟨ambient,side⟩
  apply Filter.tendsto_def.mpr
  intro D dn
  obtain ⟨O,od,oo,lo⟩:=mem_nhds_iff.mp dn
  obtain ⟨U,V',_,uo,vo,_,_,_,mark,window⟩:=
    H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch
      l O univ oo lo isOpen_univ (mem_univ _)
  have uMem:∀ᶠ x in F,(u x).val∈U:=ambient.eventually (uo.mem_nhds mark.1)
  have vMem:∀ᶠ x in F,(u x).val∈V':=approach.eventually mark.2
  filter_upwards [uMem,vMem] with x xu xv
  exact od (window ⟨xu,vo.mem_nhds xv⟩)

/-- For the real section maps over a whole compact angular set, one uses
one radius before counting. The hypotheses are checked locally on the
actual event and physical side. This is forward source ownership, not
disjointness of projected quotient ends, which is the later conclusion. -/
theorem one_physical_compact_marked_angle_set_enters_its_own_separated_counting_window_at_every_sufficiently_small_positive_radius
    {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
    [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))
    (B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
    {C:Type*}[TopologicalSpace C](K:Set C)(kc:IsCompact K)
    (l:C→ActualS1OriginalLabel H)(side:C→Set M)(G:ℝ×C→H.outside)
    (W:Set (ActualS1OriginalLabel H))(op:IsOpen W)(inside:∀y∈K,l y∈W)
    (real:∀y∈K,(l y).germ=𝓝[side y] (l y).point)
    (read:∀y∈K,let L:=𝓝[{z:ℝ×C|0<z.1}] ((0:ℝ),y)
       Tendsto (fun z=>(G z).val) L (𝓝 (l y).point) ∧ ∀ᶠ z in L,(G z).val∈side y):
    ∃δ>0,∀r∈Ioo (0:ℝ) δ,∀y∈K,originalActualExteriorCanonicalInterior H.outside B (G (r,y))∈W:=by
  classical
  let U:Set (ℝ×C):={z|0<z.1}
  let T:Set (ℝ×C):={z | 0 < z.1 → originalActualExteriorCanonicalInterior H.outside B (G z) ∈ W}
  have inc:({0}:Set ℝ)×ˢK⊆interior T:=by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have t0:t=0:=ht
    subst t
    obtain ⟨base,stays⟩:=read y hy
    have tends:=the_actual_canonical_interior_mark_converges_to_the_specified_original_edge_germ_when_its_true_points_remain_in_the_same_physical_side
      H B (𝓝[U] ((0:ℝ),y)) G (l y) (side y) (real y hy) base stays
    have w:{z:ℝ×C|originalActualExteriorCanonicalInterior H.outside B (G z)∈W}∈𝓝[U] ((0:ℝ),y):=
      tends.eventually (op.mem_nhds (inside y hy))
    obtain ⟨O,o,within⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp w
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_of_superset o (fun {z} hz hu => within ⟨hz,hu⟩)
  obtain ⟨A,D,ao,_,zero,angles,rect⟩:=
    generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) kc isOpen_interior inc
  obtain ⟨δ,dp,small⟩:=Metric.mem_nhds_iff.mp (ao.mem_nhds (zero (mem_singleton _)))
  refine ⟨δ,dp,?_⟩
  intro r hr y hy
  have rA:r∈A:=small (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr.1] using hr.2)
  exact (interior_subset (rect (show (r,y)∈A×ˢD from ⟨rA,angles hy⟩))) hr.1

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_original_marked_section_and_its_native_packets_produce_disjoint_open_label_ownership_of_all_deep_source_points_with_one_compact_projected_remainder

#print axioms EMClassification.C30RSeatEnds.one_physical_compact_marked_angle_set_enters_its_own_separated_counting_window_at_every_sufficiently_small_positive_radius
