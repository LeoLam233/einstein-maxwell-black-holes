import C30RSeatSpin.OriginalPhysicalTheSameNativeAngularFanIsExactlyAFiniteTwoDimensionalSimplicialRealizationR3
import C30RSeatSpin.OriginalPhysicalTheSameModTwoAngularFillingsRemoveTheTrueCollarSpinSignMonodromyR2

/-! The actual finite angular triangulation reads the original mod-two
filled singular cycles. A compatible sign on all of its real edges
defines a discrete sign cover on the original positive-coordinate open
stars. The actual double-cover splitting makes the sign an exact
vertex coboundary. No abstract singular/simplicial comparison is used. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology unitInterval
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

namespace ActualOriginalAngularFiniteSimplicialRealization
variable {L X : Type*} [TopologicalSpace X]
variable (R : ActualOriginalAngularFiniteSimplicialRealization L X)

def actualOpenStar (i : L) : Set X := {x | 0<(R.sameCarrier x).val i}

theorem actual_open_star_is_open (i : L) : IsOpen (R.actualOpenStar i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp (continuous_subtype_val.comp R.sameCarrier.continuous))

theorem the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face
    (x : X) (T : Set L) (present : ∀ i∈T,x∈R.actualOpenStar i) : T∈R.complex := by
  letI : Finite L := R.labelsFinite
  letI : Fintype L := Fintype.ofFinite L
  obtain ⟨cell,m⟩ := mem_iUnion.mp (R.sameCarrier x).property
  obtain ⟨recorded,loc⟩ := mem_iUnion.mp m
  have data := (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support cell)
      (R.sameCarrier x).val).1 loc
  refine R.everyFacePresent cell recorded T ?_
  intro i hi
  by_contra outside
  have pos : 0<(R.sameCarrier x).val i := present i hi
  rw [data.2.2 i outside] at pos
  exact (lt_irrefl _ pos)

theorem every_actual_original_angular_point_belongs_to_a_true_positive_label_open_star (x : X) :
    ∃ i,x∈R.actualOpenStar i := by
  classical
  letI : Finite L := R.labelsFinite
  letI : Fintype L := Fintype.ofFinite L
  obtain ⟨cell,m⟩ := mem_iUnion.mp (R.sameCarrier x).property
  obtain ⟨_,loc⟩ := mem_iUnion.mp m
  have data := (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support cell)
      (R.sameCarrier x).val).1 loc
  by_contra no
  have each (i : L) : (R.sameCarrier x).val i≤0 :=
    le_of_not_gt (fun gt=>no ⟨i,gt⟩)
  have total : (∑ i,(R.sameCarrier x).val i)≤∑ _ : L,(0:ℝ) := by
    apply Finset.sum_le_sum
    exact fun i _=>each i
  simp only [data.2.1,Finset.sum_const_zero] at total
  exact (not_le_of_gt zero_lt_one) total

def actualPhysicallyNamedVertex (i : L) (hi : ({i}:Set L)∈R.complex) : X :=
  R.sameCarrier.symm ⟨actualNativeWireCoordinateUnit i,
    mem_iUnion.mpr ⟨{i},mem_iUnion.mpr ⟨hi,subset_convexHull ℝ _ ⟨i,mem_singleton _,rfl⟩⟩⟩⟩

theorem exact_original_vertex_weight (i : L) (hi : ({i}:Set L)∈R.complex) :
    (R.sameCarrier (R.actualPhysicallyNamedVertex i hi)).val=actualNativeWireCoordinateUnit i :=
  congrArg Subtype.val (R.sameCarrier.apply_symm_apply _)

theorem each_true_open_star_point_is_joined_to_its_own_actual_vertex_without_leaving_that_one_star
    (i : L) (hi : ({i}:Set L)∈R.complex) (x : X) (hx : x∈R.actualOpenStar i) :
    ∃ γ : Path x (R.actualPhysicallyNamedVertex i hi),∀t,γ t∈R.actualOpenStar i := by
  letI : Finite L := R.labelsFinite
  letI : Fintype L := Fintype.ofFinite L
  obtain ⟨cell,hcell⟩ := mem_iUnion.mp (R.sameCarrier x).property
  obtain ⟨cellR,atcell⟩ := mem_iUnion.mp hcell
  have xp : 0<(R.sameCarrier x).val i := hx
  have lcell : i∈cell := by
    have data := (Set.ext_iff.mp
      (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support cell)
        (R.sameCarrier x).val).1 atcell
    by_contra no
    exact (ne_of_gt xp) (data.2.2 i no)
  let y := actualNativeWireCoordinateUnit i
  have ycell : y∈actualNativeAngularCoordinateSimplex cell := subset_convexHull ℝ _ ⟨i,lcell,rfl⟩
  let ray (t : unitInterval) := (1-t.val) • (R.sameCarrier x).val+t.val • y
  have rayC : Continuous ray := by
    unfold ray
    fun_prop
  have line (t : unitInterval) : ray t∈actualNativeAngularCoordinateSimplex cell :=
    (convex_convexHull ℝ _) atcell ycell (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  let take (t : unitInterval) : (⋃ τ∈R.complex,actualNativeAngularCoordinateSimplex τ) :=
    ⟨ray t,mem_iUnion.mpr ⟨cell,mem_iUnion.mpr ⟨cellR,line t⟩⟩⟩
  have tc : Continuous take := rayC.subtype_mk _
  let gamma : Path x (R.actualPhysicallyNamedVertex i hi) :=
    { toContinuousMap := ⟨R.sameCarrier.symm ∘ take,R.sameCarrier.symm.continuous.comp tc⟩
      source' := by
        change R.sameCarrier.symm (take 0)=x
        have r : take 0=R.sameCarrier x := Subtype.ext (by simp [take,ray])
        rw [r,R.sameCarrier.symm_apply_apply]
      target' := by
        change R.sameCarrier.symm (take 1)=R.actualPhysicallyNamedVertex i hi
        exact congrArg R.sameCarrier.symm (Subtype.ext (by simp [take,ray,y,actualPhysicallyNamedVertex])) }
  refine ⟨gamma,fun t=>?_⟩
  change 0<(R.sameCarrier (R.sameCarrier.symm (take t))).val i
  rw [R.sameCarrier.apply_symm_apply]
  change 0<(1-t.val)*(R.sameCarrier x).val i+t.val*actualNativeWireCoordinateUnit i i
  rw [actualNativeWireCoordinateUnit_self,mul_one]
  rcases t.property.1.eq_or_lt with eq|pos
  · rw [←eq,sub_zero,one_mul,add_zero]
    exact xp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) xp.le) pos

theorem each_actual_recorded_edge_has_a_point_in_both_of_its_own_positive_label_stars
    (i j : L) (hij : ({i,j}:Set L)∈R.complex) :
    ∃ x,x∈R.actualOpenStar i ∧ x∈R.actualOpenStar j := by
  classical
  let k := ({i,j}:Set L)
  let u := actualNativeWireCoordinateUnit i
  let v := actualNativeWireCoordinateUnit j
  let m := (1/2:ℝ) • u+(1/2:ℝ) • v
  have ui : u∈actualNativeAngularCoordinateSimplex k := subset_convexHull ℝ _ ⟨i,by simp [k],rfl⟩
  have vj : v∈actualNativeAngularCoordinateSimplex k := subset_convexHull ℝ _ ⟨j,by simp [k],rfl⟩
  have mInside : m∈actualNativeAngularCoordinateSimplex k :=
    (convex_convexHull ℝ _) ui vj (by norm_num) (by norm_num) (by norm_num)
  let q : (⋃ τ∈R.complex,actualNativeAngularCoordinateSimplex τ) :=
    ⟨m,mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hij,mInside⟩⟩⟩
  refine ⟨R.sameCarrier.symm q,?_ ,?_⟩
  · change 0<(R.sameCarrier (R.sameCarrier.symm q)).val i
    rw [R.sameCarrier.apply_symm_apply]
    change 0<(1/2:ℝ)*actualNativeWireCoordinateUnit i i+(1/2:ℝ)*actualNativeWireCoordinateUnit j i
    rw [actualNativeWireCoordinateUnit_self,mul_one]
    have b : 0≤actualNativeWireCoordinateUnit j i := by unfold actualNativeWireCoordinateUnit; split_ifs <;> norm_num
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) b)
  · change 0<(R.sameCarrier (R.sameCarrier.symm q)).val j
    rw [R.sameCarrier.apply_symm_apply]
    change 0<(1/2:ℝ)*actualNativeWireCoordinateUnit i j+(1/2:ℝ)*actualNativeWireCoordinateUnit j j
    rw [actualNativeWireCoordinateUnit_self,mul_one]
    have b : 0≤actualNativeWireCoordinateUnit i j := by unfold actualNativeWireCoordinateUnit; split_ifs <;> norm_num
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) b) (by norm_num)

private theorem a_sign_locally_constant_at_every_point_of_the_same_actual_parameter_interval_has_equal_ends
    (s : unitInterval→ZMod 2) (near : ∀ t,s=ᶠ[𝓝 t] fun _=>s t) :
    s 0=s 1 := by
  let P := {t : unitInterval | s t=s 0}
  have Po : IsOpen P := isOpen_iff_mem_nhds.mpr (fun t ht=>
    (near t).mono (fun z hz=>show z∈P from hz.trans ht))
  have Pc : IsOpen Pᶜ := isOpen_iff_mem_nhds.mpr (fun t ht=>
    (near t).mono (fun z hz=>show z∈Pᶜ from fun hr=>ht (hz.symm.trans hr)))
  have un : (univ : Set unitInterval)⊆P :=
    isPreconnected_univ.subset_left_of_subset_union Po Pc
      (Set.disjoint_left.mpr fun _ a b=>b a)
      (fun z _=>em (z∈P)) ⟨0,mem_univ _,rfl⟩
  exact (un (mem_univ (1:unitInterval))).symm

theorem the_same_actual_mod_two_angular_fillings_make_every_simplicial_edge_sign_a_true_vertex_coboundary
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z)
    (sign : L→L→ZMod 2)
    (diagonal : ∀ i,({i}:Set L)∈R.complex→sign i i=0)
    (triangle : ∀ i j k,({i,j,k}:Set L)∈R.complex→sign i j+sign j k=sign i k) :
    ∃ a : L→ZMod 2,∀ i j,({i,j}:Set L)∈R.complex→a j-a i=sign i j := by
  classical
  let b : X := Classical.choice inferInstance
  let pick (x : X) : L := Classical.choose (R.every_actual_original_angular_point_belongs_to_a_true_positive_label_open_star x)
  have picked (x : X) : x∈R.actualOpenStar (pick x) :=
    Classical.choose_spec (R.every_actual_original_angular_point_belongs_to_a_true_positive_label_open_star x)
  have atVertex (i : L) (hi : ({i}:Set L)∈R.complex) : pick (R.actualPhysicallyNamedVertex i hi)=i := by
    have pos : 0<(R.sameCarrier (R.actualPhysicallyNamedVertex i hi)).val (pick (R.actualPhysicallyNamedVertex i hi)) :=
      picked (R.actualPhysicallyNamedVertex i hi)
    rw [R.exact_original_vertex_weight] at pos
    by_contra different
    rw [actualNativeWireCoordinateUnit_of_ne different] at pos
    exact lt_irrefl _ pos
  let cover : ActualSignCocycleCover X :=
    { U := fun x=>R.actualOpenStar (pick x)
      open_U := fun x=>R.actual_open_star_is_open (pick x)
      mem_U := picked
      sign := fun x y _=>sign (pick x) (pick y)
      localSign := fun _ _ _ _=>Filter.Eventually.of_forall (fun _=>rfl)
      self := fun x y atStar=>diagonal (pick x)
        (R.the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face y {pick x}
          (fun i hi=> (mem_singleton_iff.mp hi).symm ▸ atStar))
      cycle := fun x y w p hx hy hw=>triangle (pick x) (pick y) (pick w)
        (R.the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face p {pick x,pick y,pick w}
          (by
            intro i hi
            have h : i=pick x ∨ i=pick y ∨ i=pick w := hi
            rcases h with rfl|rfl|rfl
            · exact hx
            · exact hy
            · exact hw)) }
  obtain ⟨g,near,gap⟩ := the_same_original_sign_cover_has_locally_constant_gauges_from_its_own_mod_two_angular_fillings cover b filled
  let a (i : L) : ZMod 2 :=
    if hi : ({i}:Set L)∈R.complex then g (R.actualPhysicallyNamedVertex i hi) (R.actualPhysicallyNamedVertex i hi)
    else 0
  have constant (i : L) (hi : ({i}:Set L)∈R.complex) (x : X) (hx : x∈R.actualOpenStar i) :
      g (R.actualPhysicallyNamedVertex i hi) x=a i := by
    let v := R.actualPhysicallyNamedVertex i hi
    obtain ⟨γ,whole⟩ := R.each_true_open_star_point_is_joined_to_its_own_actual_vertex_without_leaving_that_one_star i hi x hx
    let value t := g v (γ t)
    have locallySame (t : unitInterval) : value=ᶠ[𝓝 t] fun _=>value t := by
      have inRoom : γ t∈cover.U v := by
        change γ t∈R.actualOpenStar (pick v)
        rw [atVertex i hi]
        exact whole t
      exact (near v (γ t) inRoom).comp_tendsto γ.continuous.continuousAt
    have read := a_sign_locally_constant_at_every_point_of_the_same_actual_parameter_interval_has_equal_ends value locallySame
    change g v (γ 0)=g v (γ 1) at read
    rw [γ.source,γ.target] at read
    simpa only [a,dif_pos hi] using read
  refine ⟨a,fun i j onEdge=>?_⟩
  have hi : ({i}:Set L)∈R.complex := R.everyFacePresent _ onEdge _ (fun x h=>Or.inl (mem_singleton_iff.mp h))
  have hj : ({j}:Set L)∈R.complex := R.everyFacePresent _ onEdge _ (fun x h=>Or.inr h)
  obtain ⟨x,xi,xj⟩ := R.each_actual_recorded_edge_has_a_point_in_both_of_its_own_positive_label_stars i j onEdge
  let v := R.actualPhysicallyNamedVertex i hi
  let w := R.actualPhysicallyNamedVertex j hj
  have xv : x∈cover.U v := by change x∈R.actualOpenStar (pick v); rwa [atVertex i hi]
  have xw : x∈cover.U w := by change x∈R.actualOpenStar (pick w); rwa [atVertex j hj]
  have read := gap v w x ⟨xv,xw⟩
  change g w x-g v x=sign (pick v) (pick w) at read
  rw [atVertex i hi,atVertex j hj,constant i hi x xi,constant j hj x xj] at read
  exact read

end ActualOriginalAngularFiniteSimplicialRealization

universe u

theorem the_same_actual_original_compact_smooth_angle_has_a_finite_triangulation_with_no_mod_two_edge_obstruction
    {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace OriginalNativeAnglePlane X] [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z) :
    ∃ L : Type u,∃ R : ActualOriginalAngularFiniteSimplicialRealization L X,
      ∀ sign : L→L→ZMod 2,
        (∀ i,({i}:Set L)∈R.complex→sign i i=0)→
        (∀ i j k,({i,j,k}:Set L)∈R.complex→sign i j+sign j k=sign i k)→
        ∃ a : L→ZMod 2,∀ i j,({i,j}:Set L)∈R.complex→a j-a i=sign i j := by
  obtain ⟨L,⟨R⟩⟩ :=
    the_actual_original_compact_smooth_angular_surface_has_a_finite_geometric_two_dimensional_simplicial_realization (Y:=X)
  exact ⟨L,R,fun s d c=>R.the_same_actual_mod_two_angular_fillings_make_every_simplicial_edge_sign_a_true_vertex_coboundary filled s d c⟩

#print axioms the_same_actual_original_compact_smooth_angle_has_a_finite_triangulation_with_no_mod_two_edge_obstruction

#print axioms ActualOriginalAngularFiniteSimplicialRealization.each_true_open_star_point_is_joined_to_its_own_actual_vertex_without_leaving_that_one_star
#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_same_actual_mod_two_angular_fillings_make_every_simplicial_edge_sign_a_true_vertex_coboundary
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
