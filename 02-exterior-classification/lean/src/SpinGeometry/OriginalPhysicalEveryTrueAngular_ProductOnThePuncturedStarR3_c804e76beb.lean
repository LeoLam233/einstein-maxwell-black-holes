import C30RSeatSpin.OriginalPhysicalEachActualOpenAngularStarContractsToItsOwnVertexAndKeepsOnePhysicalSpokeInEveryCommonCell
import C30RSeatSpin.OriginalPhysicalTheSameConnectedAngularSurfaceStaysPreconnectedAfterDeletingEveryFiniteSetOfActualPointsR2

/-! Retain the actual native star in the same finite angular triangulation.
Its complement of the original vertex is literally the radial product
with that same geometric link, and the latter is connected by the true
two-dimensional punctured rooms. This supplies local regularity for
cutting the already-selected primal and dual trees, without an external
vertex-link or spherical-surface assumption. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology unitInterval
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

universe u
variable {X K : Type u} [TopologicalSpace X]
namespace ActualOriginalAngularFiniteSimplicialRealization
variable (R : ActualOriginalAngularFiniteSimplicialRealization K X)

def nativeOriginalLink (i : R.ActiveVertex) : Set X :=
  {x | (R.sameCarrier x).val i.val=0 ∧
    ∃ s∈R.complex,i.val∈s ∧ x∈R.nativeBarycentricCell s}

def nativeOriginalPuncturedStar (i : R.ActiveVertex) : Set X :=
  R.actualOpenStar i.val \ {R.actualPhysicallyNamedVertex i.val i.property}

private theorem native_weightData {s : Set K} {x : X} (hx : x∈R.nativeBarycentricCell s) :
    letI : Finite K := R.labelsFinite
    letI : Fintype K := Fintype.ofFinite K
    (∀ j,0≤(R.sameCarrier x).val j) ∧
      (∑ j,(R.sameCarrier x).val j)=1 ∧ ∀ j∉s,(R.sameCarrier x).val j=0 := by
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  exact (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support s)
    (R.sameCarrier x).val).1 hx

private theorem native_star_weight_below_one (i : R.ActiveVertex) (x : R.nativeOriginalPuncturedStar i) :
    (R.sameCarrier x.val).val i.val<1 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let a := (R.sameCarrier x.val).val
  have h := R.native_weightData (R.nativeActualSimplexAt x.val).property.2
  have le₁ : a i.val≤1 := by
    rw [←h.2.1]
    exact Finset.single_le_sum (fun j (_ : j∈(Finset.univ:Finset K))=>h.1 j) (Finset.mem_univ i.val)
  have eraseSum : (∑ j∈(Finset.univ:Finset K).erase i.val,a j)+a i.val=1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i.val)).trans h.2.1
  refine lt_of_le_of_ne le₁ ?_
  intro ea
  have zeroSum : ∑ j∈(Finset.univ:Finset K).erase i.val,a j=0 := by linarith only [eraseSum,ea]
  have atj (j : K) (jn : j≠i.val) : a j=0 := by
    apply le_antisymm _ (h.1 j)
    rw [←zeroSum]
    exact Finset.single_le_sum (fun j _=>h.1 j) (Finset.mem_erase.mpr ⟨jn,Finset.mem_univ j⟩)
  apply x.property.2
  apply mem_singleton_iff.mpr
  apply R.sameCarrier.injective
  apply Subtype.ext
  rw [R.exact_original_vertex_weight]
  funext j
  by_cases eq : j=i.val
  · subst j
    simpa only [actualNativeWireCoordinateUnit_self] using ea
  · change a j=actualNativeWireCoordinateUnit i.val j
    rw [atj j eq,actualNativeWireCoordinateUnit_of_ne eq]

private def nativeOriginalStarProjectionCoordinates (i : R.ActiveVertex)
    (x : R.nativeOriginalPuncturedStar i) (j : K) : ℝ := by
  classical
  exact if j=i.val then 0 else (R.sameCarrier x.val).val j/(1-(R.sameCarrier x.val).val i.val)

private theorem native_original_star_projection_is_still_in_its_own_containing_cell
    (i : R.ActiveVertex) (x : R.nativeOriginalPuncturedStar i) {s : Set K}
    (hs : x.val∈R.nativeBarycentricCell s) :
    R.nativeOriginalStarProjectionCoordinates i x∈actualNativeAngularCoordinateSimplex s := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let a := (R.sameCarrier x.val).val
  let b := R.nativeOriginalStarProjectionCoordinates i x
  have p : 0<1-a i.val := sub_pos.mpr (R.native_star_weight_below_one i x)
  have data := R.native_weightData hs
  have del : (∑ j∈(Finset.univ:Finset K).erase i.val,a j)=1-a i.val := by
    have H : (∑ j∈(Finset.univ:Finset K).erase i.val,a j)+a i.val=1 :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i.val)).trans data.2.1
    linarith only [H]
  apply (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support s) b).mpr
  change (∀ j,0≤b j) ∧ (∑ j,b j)=1 ∧ ∀ j∉s,b j=0
  refine ⟨?_,?_,?_⟩
  · intro j
    change 0≤(if j=i.val then 0 else a j/(1-a i.val))
    split_ifs
    · exact le_rfl
    · exact div_nonneg (data.1 j) p.le
  · have zero : b i.val=0 := by simp [b,nativeOriginalStarProjectionCoordinates]
    rw [←Finset.sum_erase_add (Finset.univ : Finset K) b (Finset.mem_univ i.val),zero,add_zero]
    have term (j : K) (hj : j∈(Finset.univ:Finset K).erase i.val) : b j=a j/(1-a i.val) :=
      if_neg (Finset.mem_erase.mp hj).1
    rw [Finset.sum_congr rfl term,←Finset.sum_div,del,div_self p.ne']
  · intro j hj
    change (if j=i.val then 0 else a j/(1-a i.val))=0
    split_ifs
    · rfl
    · have z : a j=0 := data.2.2 j hj
      rw [z,zero_div]

def nativeOriginalStarProjectToLink (i : R.ActiveVertex) (x : R.nativeOriginalPuncturedStar i) :
    R.nativeOriginalLink i := by
  let S := R.nativeActualSimplexAt x.val
  let u := R.nativeOriginalStarProjectionCoordinates i x
  have member := R.native_original_star_projection_is_still_in_its_own_containing_cell i x S.property.2
  let y : ⋃ s∈R.complex,actualNativeAngularCoordinateSimplex s :=
    ⟨u, mem_iUnion.mpr ⟨S.val,mem_iUnion.mpr ⟨S.property.1,member⟩⟩⟩
  have original := congrArg Subtype.val (R.sameCarrier.apply_symm_apply y)
  refine ⟨R.sameCarrier.symm y,?_⟩
  change (R.sameCarrier (R.sameCarrier.symm y)).val i.val=0 ∧ _
  refine ⟨?_,S.val,S.property.1,R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 x.property.1,?_⟩
  · rw [original]
    simp [y,u,nativeOriginalStarProjectionCoordinates]
  · change (R.sameCarrier (R.sameCarrier.symm y)).val∈actualNativeAngularCoordinateSimplex S.val
    rwa [original]

theorem nativeOriginalStarProjectToLink_read (i : R.ActiveVertex) (x : R.nativeOriginalPuncturedStar i) :
    (R.sameCarrier (R.nativeOriginalStarProjectToLink i x).val).val=R.nativeOriginalStarProjectionCoordinates i x := by
  unfold nativeOriginalStarProjectToLink
  rw [R.sameCarrier.apply_symm_apply]

theorem nativeOriginalStarProjectToLink_continuous (i : R.ActiveVertex) :
    Continuous (R.nativeOriginalStarProjectToLink i) := by
  classical
  have a : Continuous (fun x : R.nativeOriginalPuncturedStar i=>(R.sameCarrier x.val).val) :=
    continuous_subtype_val.comp (R.sameCarrier.continuous.comp continuous_subtype_val)
  have each (j : K) : Continuous (fun x : R.nativeOriginalPuncturedStar i=>(R.sameCarrier x.val).val j) :=
    (continuous_apply j).comp a
  have q : Continuous (R.nativeOriginalStarProjectionCoordinates i) := by
    apply continuous_pi
    intro j
    by_cases e : j=i.val
    · simp only [nativeOriginalStarProjectionCoordinates,e,ite_true]
      exact continuous_const
    · simp only [nativeOriginalStarProjectionCoordinates,e,ite_false]
      exact (each j).div (continuous_const.sub (each i.val))
        (fun x=>(sub_pos.mpr (R.native_star_weight_below_one i x)).ne')
  unfold nativeOriginalStarProjectToLink
  exact (R.sameCarrier.symm.continuous.comp (q.subtype_mk _)).subtype_mk _

def nativeOriginalStarRadialPoint (i : R.ActiveVertex)
    (w : Ioo (0:ℝ) 1 × R.nativeOriginalLink i) : R.nativeOriginalPuncturedStar i := by
  let p := R.actualPhysicallyNamedVertex i.val i.property
  let t : unitInterval := ⟨w.1.val,w.1.property.1.le,w.1.property.2.le⟩
  let z := R.nativeActualBarycentricInterpolation w.2.val p t
  have place : z∈⋃ s∈R.complex,actualNativeAngularCoordinateSimplex s := by
    obtain ⟨s,hs,si,zs⟩ := w.2.property.2
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,
      R.nativeActualBarycentricInterpolation_lies_in_its_same_cell zs
        (R.nativeVertex_is_in_each_own_recorded_barycentric_cell i si) t⟩⟩
  let Z : ⋃ s∈R.complex,actualNativeAngularCoordinateSimplex s := ⟨z,place⟩
  let x := R.sameCarrier.symm Z
  have xCoord : (R.sameCarrier x).val=z := congrArg Subtype.val (R.sameCarrier.apply_symm_apply Z)
  have weight : (R.sameCarrier x).val i.val=w.1.val := by
    rw [xCoord]
    change (1-t.val)*(R.sameCarrier w.2.val).val i.val+t.val*(R.sameCarrier p).val i.val=w.1.val
    rw [w.2.property.1,R.exact_original_vertex_weight,actualNativeWireCoordinateUnit_self,mul_zero,zero_add,mul_one]
  refine ⟨x,?_⟩
  constructor
  · change 0<(R.sameCarrier x).val i.val
    rw [weight]
    exact w.1.property.1
  · intro h
    have e : x=p := mem_singleton_iff.mp h
    rw [e,R.exact_original_vertex_weight,actualNativeWireCoordinateUnit_self] at weight
    exact w.1.property.2.ne weight.symm

theorem nativeOriginalStarRadialPoint_read (i : R.ActiveVertex)
    (w : Ioo (0:ℝ) 1 × R.nativeOriginalLink i) :
    (R.sameCarrier (R.nativeOriginalStarRadialPoint i w).val).val=
      (1-w.1.val)•(R.sameCarrier w.2.val).val+w.1.val•actualNativeWireCoordinateUnit i.val := by
  unfold nativeOriginalStarRadialPoint
  rw [R.sameCarrier.apply_symm_apply]
  change (1-w.1.val)•(R.sameCarrier w.2.val).val+
    w.1.val•(R.sameCarrier (R.actualPhysicallyNamedVertex i.val i.property)).val=_
  rw [R.exact_original_vertex_weight]

theorem nativeOriginalStarRadialPoint_continuous (i : R.ActiveVertex) :
    Continuous (R.nativeOriginalStarRadialPoint i) := by
  have t : Continuous (fun w : Ioo (0:ℝ) 1 × R.nativeOriginalLink i=>w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have z : Continuous (fun w : Ioo (0:ℝ) 1 × R.nativeOriginalLink i=>(R.sameCarrier w.2.val).val) :=
    continuous_subtype_val.comp (R.sameCarrier.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have k : Continuous (fun w : Ioo (0:ℝ) 1 × R.nativeOriginalLink i=>
    (1-w.1.val)•(R.sameCarrier w.2.val).val+w.1.val•actualNativeWireCoordinateUnit i.val) :=
    ((continuous_const.sub t).smul z).add (t.smul continuous_const)
  have equiv := R.sameCarrier.symm.continuous.comp ((k.congr fun w=>(R.nativeOriginalStarRadialPoint_read i w).symm).subtype_mk
    (fun w=>(R.sameCarrier (R.nativeOriginalStarRadialPoint i w).val).property))
  apply Continuous.subtype_mk
  convert equiv using 1
  funext w
  exact (R.sameCarrier.symm_apply_apply (R.nativeOriginalStarRadialPoint i w).val).symm

def nativeOriginalPuncturedStarHomeo (i : R.ActiveVertex) :
    R.nativeOriginalPuncturedStar i ≃ₜ (Ioo (0:ℝ) 1 × R.nativeOriginalLink i) := by
  classical
  let P (x : R.nativeOriginalPuncturedStar i) : Ioo (0:ℝ) 1 × R.nativeOriginalLink i :=
    (⟨(R.sameCarrier x.val).val i.val,x.property.1,R.native_star_weight_below_one i x⟩,R.nativeOriginalStarProjectToLink i x)
  have w (z : Ioo (0:ℝ) 1 × R.nativeOriginalLink i) :
      (R.sameCarrier (R.nativeOriginalStarRadialPoint i z).val).val i.val=z.1.val := by
    rw [R.nativeOriginalStarRadialPoint_read]
    change (1-z.1.val)*(R.sameCarrier z.2.val).val i.val+z.1.val*actualNativeWireCoordinateUnit i.val i.val=z.1.val
    rw [z.2.property.1,actualNativeWireCoordinateUnit_self,mul_zero,zero_add,mul_one]
  refine ⟨⟨P,R.nativeOriginalStarRadialPoint i,?_,?_⟩,?_,R.nativeOriginalStarRadialPoint_continuous i⟩
  · intro x
    apply Subtype.ext
    apply R.sameCarrier.injective
    apply Subtype.ext
    rw [R.nativeOriginalStarRadialPoint_read]
    change (1-(R.sameCarrier x.val).val i.val)•(R.sameCarrier (R.nativeOriginalStarProjectToLink i x).val).val+
      (R.sameCarrier x.val).val i.val•actualNativeWireCoordinateUnit i.val=(R.sameCarrier x.val).val
    rw [R.nativeOriginalStarProjectToLink_read]
    funext j
    let m := (R.sameCarrier x.val).val i.val
    let b := (R.sameCarrier x.val).val j
    change (1-m)*(if j=i.val then 0 else b/(1-m))+m*actualNativeWireCoordinateUnit i.val j=b
    by_cases e : j=i.val
    · subst j
      simp [m,b,actualNativeWireCoordinateUnit_self]
    · rw [if_neg e,actualNativeWireCoordinateUnit_of_ne e,mul_zero,add_zero]
      have p : 1-m≠0 := (sub_pos.mpr (R.native_star_weight_below_one i x)).ne'
      field_simp [p]
  · intro z
    apply Prod.ext
    · apply Subtype.ext
      exact w z
    · apply Subtype.ext
      apply R.sameCarrier.injective
      apply Subtype.ext
      change (R.sameCarrier (R.nativeOriginalStarProjectToLink i (R.nativeOriginalStarRadialPoint i z)).val).val=(R.sameCarrier z.2.val).val
      rw [R.nativeOriginalStarProjectToLink_read]
      funext j
      unfold nativeOriginalStarProjectionCoordinates
      rw [w,R.nativeOriginalStarRadialPoint_read]
      by_cases e : j=i.val
      · subst j
        rw [if_pos rfl,z.2.property.1]
      · rw [if_neg e]
        change ((1-z.1.val)*(R.sameCarrier z.2.val).val j+z.1.val*actualNativeWireCoordinateUnit i.val j)/(1-z.1.val)=_
        rw [actualNativeWireCoordinateUnit_of_ne e,mul_zero,add_zero]
        field_simp [(sub_pos.mpr z.1.property.2).ne']
  · apply Continuous.prodMk
    · exact ((continuous_apply i.val).comp (continuous_subtype_val.comp
        (R.sameCarrier.continuous.comp continuous_subtype_val))).subtype_mk _
    · exact R.nativeOriginalStarProjectToLink_continuous i

theorem every_actual_native_angular_vertex_has_a_connected_original_link
    [T2Space X] [ChartedSpace OriginalNativeAnglePlane X] (i : R.ActiveVertex) :
    IsConnected (R.nativeOriginalLink i) := by
  let p := R.actualPhysicallyNamedVertex i.val i.property
  letI := (R.nativePositiveStar_simplyConnected i).simplyConnectedSpace
  have star : IsConnected (R.actualOpenStar i.val) := isConnected_iff_connectedSpace.mpr inferInstance
  have o := R.actual_open_star_is_open i.val
  obtain ⟨B,_,_,sub,near⟩ := the_actual_angular_point_has_a_true_punctured_connected_room_in_every_own_open_neighbourhood
    p (R.actualOpenStar i.val) o (R.nativeVertexOpenStar_contains_its_actual_vertex i)
  have starP : IsPreconnected (R.nativeOriginalPuncturedStar i) :=
    the_same_true_open_preconnected_angular_region_survives_deleting_one_physical_point
      _ o star.isPreconnected p (R.nativeVertexOpenStar_contains_its_actual_vertex i)
  have starN : (R.nativeOriginalPuncturedStar i).Nonempty := by
    obtain ⟨q,hq⟩ := near.1
    exact ⟨q,sub hq.1,hq.2⟩
  letI : ConnectedSpace (R.nativeOriginalPuncturedStar i) := isConnected_iff_connectedSpace.mp ⟨starN,starP⟩
  let H := R.nativeOriginalPuncturedStarHomeo i
  let P : R.nativeOriginalPuncturedStar i→R.nativeOriginalLink i := Prod.snd ∘ H
  have pc : Continuous P := continuous_snd.comp H.continuous
  have sur : Surjective P := by
    intro z
    let t : Ioo (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
    refine ⟨H.symm (t,z),?_⟩
    change (H (H.symm (t,z))).2=z
    rw [H.apply_symm_apply]
  have cc : ConnectedSpace (R.nativeOriginalLink i) := sur.connectedSpace pc
  exact isConnected_iff_connectedSpace.mpr cc

#print axioms nativeOriginalPuncturedStarHomeo
#print axioms every_actual_native_angular_vertex_has_a_connected_original_link
end ActualOriginalAngularFiniteSimplicialRealization
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
