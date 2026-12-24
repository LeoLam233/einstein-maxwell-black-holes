import Intrinsic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Bounds.Basic

/-! A stronger acceptance test of the literal (iii). Do not assume even that
the given finite list consists of distinct end charts. Choose a subfamily,
shrink the tails and recover an actual disjoint presentation on the original
cut. Properness is used in the intrinsic cut, never in its ambient closure. -/
namespace EMClassification.ReleaseTests.GeometricData
open Set Function Topology
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  (D : GeometricData (M:=M) (S:=S))

def arm (i : Fin D.endCount) (r : ℝ) : Set S :=
  (D.finiteEnds i).cutChart '' {x : SpaceModel | r < ‖x‖}

def apart (i j : Fin D.endCount) : Prop :=
  ∃ r s : ℝ, Disjoint (D.arm i r) (D.arm j s)

theorem arm_anti (i : Fin D.endCount) {r s : ℝ} (h : r ≤ s) :
    D.arm i s ⊆ D.arm i r := image_mono (fun _ hx => h.trans_lt hx)

theorem arm_open (i : Fin D.endCount) {r : ℝ} (hr : (D.finiteEnds i).R₀ < r) :
    IsOpen (D.arm i r) := by
  let E := D.finiteEnds i
  have h : D.arm i r = E.site ∩ E.cutChartInverse ⁻¹' {x : SpaceModel | r < ‖x‖} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨E.chartTo (hr.trans hx),?_⟩
      change r < ‖E.cutChartInverse (E.cutChart x)‖
      rw [E.chartLeft (hr.trans hx)]
      exact hx
    · intro hp
      exact ⟨_,hp.2,E.chartRight hp.1⟩
  rw [h]
  exact E.chartInverseSmooth.continuousOn.isOpen_inter_preimage E.site_open
    (isOpen_lt continuous_const continuous_norm)

theorem meets_implies_inside {i j : Fin D.endCount} (together : ¬ D.apart i j)
    (t : ℝ) (late : D.radius j ≤ t) :
    ∃ u : ℝ, D.radius i ≤ u ∧ D.arm i u ⊆ D.arm j t := by
  let E := D.finiteEnds j
  let F := D.finiteEnds i
  obtain ⟨r,_,closed⟩ := D.other_end_actual_arbitrary_marking_far_tails_are_closed E
  let q := max t r
  have hq : E.R₀ < q := ((D.late j).trans_le late).trans_le (le_max_left _ _)
  let C := E.cutChart '' {x : SpaceModel | q ≤ ‖x‖}
  let K := E.cutChart '' {x : SpaceModel | q ≤ ‖x‖ ∧ ‖x‖ ≤ q}
  have hK : IsCompact K := (D.other_end_actualAFAnnulus_compactImages E (B:=q) hq).1
  obtain ⟨a,_,out⟩ := D.other_end_actual_arbitrary_marked_tail_avoids_compact_original_cut F K hK
  let u := max (D.radius i) a
  have hu : F.R₀ < u := (D.late i).trans_le (le_max_left _ _)
  have co : IsPreconnected (D.arm i u) :=
    (actualFarSpatialTail_pathConnected u (F.R₀_pos.trans hu).le).isConnected.isPreconnected.image F.cutChart
      (F.chartSmooth.continuousOn.mono fun _ hx => hu.trans hx)
  have cover : D.arm i u ⊆ D.arm j q ∪ Cᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : F.cutChart x ∈ C
    · obtain ⟨y,hy,eq⟩ := h
      have beyond : q < ‖y‖ := by
        by_contra hbad
        exact out x ((le_max_right _ _).trans_lt hx) ⟨y,⟨hy,le_of_not_gt hbad⟩,eq⟩
      exact Or.inl ⟨y,beyond,eq⟩
    · exact Or.inr h
  have sep : Disjoint (D.arm j q) Cᶜ := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    exact h ⟨x,(show q < ‖x‖ from hx).le,rfl⟩
  have hit : (D.arm i u ∩ D.arm j q).Nonempty := by
    by_contra h
    exact together ⟨u,q,disjoint_left.mpr fun _ x y => h ⟨_,x,y⟩⟩
  have sub := co.subset_left_of_subset_union (D.arm_open j hq)
    (closed q (le_max_right _ _)).isOpen_compl sep cover hit
  exact ⟨u,le_max_left _ _,sub.trans (D.arm_anti j (le_max_left _ _))⟩

theorem maximal_list :
    ∃ (k : ℕ) (f : Fin k → Fin D.endCount), Injective f ∧
    (Pairwise fun i j => D.apart (f i) (f j)) ∧
      ∀ i, ∃ j, ¬ D.apart i (f j) := by
  classical
  let good (s : Finset (Fin D.endCount)) := (↑s : Set (Fin D.endCount)).Pairwise D.apart
  let U := Finset.univ.filter good
  have empty : (∅ : Finset (Fin D.endCount)) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [good]⟩
  obtain ⟨s,hs,best⟩ := U.exists_max_image Finset.card ⟨_,empty⟩
  have pw : good s := (Finset.mem_filter.mp hs).2
  have dom (i : Fin D.endCount) : ∃ j ∈ s, ¬ D.apart i j := by
    by_cases hi : i ∈ s
    · refine ⟨i,hi,?_⟩
      rintro ⟨r,t,dis⟩
      let b := max (max r t) 0
      obtain ⟨x,hx⟩ := (actualFarSpatialTail_pathConnected b (le_max_right _ _)).nonempty
      have far : max r t < ‖x‖ := (le_max_left _ _).trans_lt hx
      exact disjoint_left.mp dis ⟨x,(le_max_left _ _).trans_lt far,rfl⟩
        ⟨x,(le_max_right _ _).trans_lt far,rfl⟩
    by_contra no
    have h (j) (hj : j ∈ s) : D.apart i j := by_contra fun n => no ⟨j,hj,n⟩
    have ins : insert i s ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro a ha b hb ne
      rcases Finset.mem_insert.mp ha with rfl | haS
      · rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact False.elim (ne rfl)
        exact h b hbS
      rcases Finset.mem_insert.mp hb with rfl | hbS
      · obtain ⟨r,t,d⟩ := h a haS
        exact ⟨t,r,d.symm⟩
      exact pw haS hbS ne
    have bad := best _ ins
    rw [Finset.card_insert_of_notMem hi] at bad
    exact Nat.not_succ_le_self _ bad
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨_,fun j => (e j).val,fun i j h => e.injective (Subtype.ext h),?_,?_⟩
  · intro i j ne
    exact pw (e i).property (e j).property (fun he => ne (e.injective (Subtype.ext he)))
  intro i
  obtain ⟨j,hj,h⟩ := dom i
  refine ⟨e.symm ⟨j,hj⟩,?_⟩
  simpa using h

theorem joint_radii {k : ℕ} (f : Fin k → Fin D.endCount)
    (pair : Pairwise fun i j => D.apart (f i) (f j)) :
    ∃ b : Fin k → ℝ, (∀ i, D.radius (f i) ≤ b i) ∧
      Pairwise fun i j => Disjoint (D.arm (f i) (b i)) (D.arm (f j) (b j)) := by
  classical
  have two (i j : Fin k) : ∃ a : ℝ, i ≠ j →
      Disjoint (D.arm (f i) a) (D.arm (f j) a) := by
    by_cases ne : i ≠ j
    · obtain ⟨r,t,h⟩ := pair ne
      exact ⟨max r t,fun _ => h.mono (D.arm_anti _ (le_max_left _ _))
        (D.arm_anti _ (le_max_right _ _))⟩
    exact ⟨0,fun h => (ne h).elim⟩
  choose a ha using two
  obtain ⟨c,bound⟩ := (Set.finite_range (fun p : Fin k × Fin k => a p.1 p.2)).bddAbove
  refine ⟨fun i => max (D.radius (f i)) c,fun _ => le_max_left _ _,?_⟩
  intro i j ne
  have le : a i j ≤ c := bound (mem_range_self (i,j))
  exact (ha i j ne).mono (D.arm_anti _ (le.trans (le_max_right _ _)))
    (D.arm_anti _ (le.trans (le_max_right _ _)))

theorem in_ambient (i : Fin D.endCount) {r : ℝ} (hr : D.radius i ≤ r) :
    endTail (D.finiteEnds i).ι r = D.cut.inclusion '' D.arm i r := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,((D.finiteEnds i).sameCut (((D.late i).trans_le hr).trans hx)).symm⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨x,hx,(D.finiteEnds i).sameCut (((D.late i).trans_le hr).trans hx)⟩

theorem select_original :
    ∃ (k : ℕ) (f : Fin k → Fin D.endCount) (b : Fin k → ℝ) (K : Set M),
      Injective f ∧ (∀ i, D.radius (f i) ≤ b i) ∧
      (Pairwise fun i j => Disjoint (endTail (D.finiteEnds (f i)).ι (b i))
        (endTail (D.finiteEnds (f j)).ι (b j))) ∧ IsCompact K ∧
      (∀ T : Fin k → Set M,
        (∀ j, endTail (D.finiteEnds (f j)).ι (b j + 1) ⊆ T j) →
        (∀ j, T j ⊆ endTail (D.finiteEnds (f j)).ι (b j)) →
        closure (range D.cut.inclusion) = K ∪ ⋃ j, T j) := by
  obtain ⟨k,f,inj,pair,dom⟩ := D.maximal_list
  obtain ⟨b,hb,dis⟩ := D.joint_radii f pair
  have far (i) : ∃ (j : Fin k) (a : ℝ), D.radius i ≤ a ∧
      D.arm i a ⊆ D.arm (f j) (b j + 1) := by
    obtain ⟨j,hj⟩ := dom i
    exact ⟨j,D.meets_implies_inside hj _ ((hb j).trans (lt_add_one _).le)⟩
  choose j a ha sub using far
  refine ⟨k,f,b,D.filling a,inj,hb,?_,D.filling_compact a,?_⟩
  · intro i l ne
    rw [D.in_ambient _ (hb i),D.in_ambient _ (hb l)]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (dis ne) hx ((D.cut.embedding.injective eq) ▸ hy)
  intro T lo hi
  have cov := D.split_cover a ha (fun i => endTail (D.finiteEnds i).ι (a i))
    (fun _ => Subset.rfl)
    (by rintro i _ ⟨x,hx,rfl⟩; exact ⟨x,(show a i < ‖x‖ from hx).le,rfl⟩)
  apply Subset.antisymm
  · conv => lhs; rw [cov]
    refine union_subset_union_right _ (iUnion_subset fun i => ?_)
    apply subset_iUnion_of_subset (j i)
    apply Subset.trans _ (lo (j i))
    rw [D.in_ambient _ (ha i),D.in_ambient _ ((hb (j i)).trans (lt_add_one _).le)]
    exact image_mono (sub i)
  apply union_subset
  · rw [cov]
    exact subset_union_left
  apply iUnion_subset
  intro l p hp
  obtain ⟨x,hx,rfl⟩ := hi l hp
  exact D.onCut (f l) x (((D.late _).trans_le (hb l)).trans hx)

/-- The physical fields, flow, cut, distinguished chart, domain of outer
communications and each retained end map have not moved. Only the list of
possibly redundant indices and the lower chart radii have changed. -/
def same_exterior (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  H.g = D.g ∧ H.F = D.F ∧ H.T = D.T ∧ H.flow = D.flow ∧
  H.cut.inclusion = D.cut.inclusion ∧ H.selectedEnd.ι = D.selectedEnd.ι ∧ H.R = D.R ∧
  H.outside = DInfinity D.g D.timeDirection D.flow D.selectedEnd.ι D.R ∧
  ∃ f : Fin H.endCount → Fin D.endCount, Injective f ∧
    ∀ i, (H.finiteEnds i).ι = (D.finiteEnds (f i)).ι ∧
      D.radius (f i) ≤ (H.finiteEnds i).R₀

theorem reduce :
    ∃ H : ClassificationInput (M:=M) (S:=S), D.same_exterior H ∧
      ∃ (a : Fin H.endCount → ℝ) (K : Set M), (∀ i, (H.finiteEnds i).R₀ < a i) ∧
        IsCompact K ∧ closure (range H.cut.inclusion) =
          K ∪ ⋃ i, (H.finiteEnds i).ι '' {x : SpaceModel | a i ≤ ‖x‖} := by
  obtain ⟨k,f,b,K,inj,hb,sep,comp,cov⟩ := D.select_original
  have late (i : Fin k) := (D.late (f i)).trans_le (hb i)
  have open_cov := cov (fun i => endTail (D.finiteEnds (f i)).ι (b i))
    (by
      rintro i _ ⟨x,hx,rfl⟩
      exact ⟨x,(lt_add_one (b i)).trans (show b i + 1 < ‖x‖ from hx),rfl⟩)
    (fun _ => Subset.rfl)
  let H : ClassificationInput (M:=M) (S:=S) := {
    hausdorff := D.hausdorff
    secondCountable := D.secondCountable
    g := D.g
    F := D.F
    g_smooth := D.g_smooth
    F_smooth := D.F_smooth
    lorentz := D.lorentz
    F_alt := D.F_alt
    timeDirection := D.timeDirection
    direction_continuous := D.direction_continuous
    timelike_direction := D.timelike_direction
    T := D.T
    flow := D.flow
    flow_smooth := D.flow_smooth
    complete_generator := D.complete_generator
    metric_stationary := D.metric_stationary
    field_stationary := D.field_stationary
    equations := D.equations
    cut := D.cut
    selectedEnd := D.selectedEnd
    R := D.R
    beyond_original_radius := D.beyond_original_radius
    future_tail := D.future_tail
    closure_with_boundary := D.closure_with_boundary
    compact_part := K
    compact_part_compact := comp
    endCount := k
    finiteEnds := fun i => raisedEnd (D.finiteEnds (f i)) (b i) (late i)
    cover_closure := open_cov
    end_tails_disjoint := sep
    globally_hyperbolic := D.globally_hyperbolic
    horizon_nonempty := D.horizon_nonempty
    slice_edge_exterior := D.slice_edge_exterior }
  refine ⟨H,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,f,inj,fun i => ⟨rfl,hb i⟩⟩,
    fun i => b i + 1,K,fun i => lt_add_one _,comp,?_⟩
  exact cov (fun i => (D.finiteEnds (f i)).ι '' {x : SpaceModel | b i + 1 ≤ ‖x‖})
    (by rintro i _ ⟨x,hx,rfl⟩; exact ⟨x,(show b i + 1 < ‖x‖ from hx).le,rfl⟩)
    (by rintro i _ ⟨x,hx,rfl⟩; exact ⟨x,(lt_add_one (b i)).trans_le (show b i + 1 ≤ ‖x‖ from hx),rfl⟩)

#print axioms meets_implies_inside
#print axioms maximal_list
#print axioms select_original
#print axioms reduce
#check reduce
end
end EMClassification.ReleaseTests.GeometricData
