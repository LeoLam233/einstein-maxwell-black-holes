import C30RSeatSpin.OriginalPhysicalEveryComplementaryFaceOfTheSameFiniteAngularContoursLiesInOneGenuinePlanarRoomR2

/-! An ordinary contour room has two sectors, and a transverse double
room has at most four. Finite covering of the original compact surface by
these very rooms gives finitely many *actual connected components* of the
complement. The finite set consists of the original faces, not model
rectangles or a nerve replacement. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

local notation "E" => OriginalNativeAnglePlane
local notation "K" => Bool×Bool

variable {X : Type*} [TopologicalSpace X]

structure ActualNativeAngularLocalSectorRoom (U : Set X) (p : X) where
  room : Set X
  open_room : IsOpen room
  center : p∈room
  sector : K→Set X
  inside : ∀ k,sector k⊆U
  preconnected : ∀ k,IsPreconnected (sector k)
  cover : room∩U⊆⋃ k,sector k

private def angularNativeHalfLine (b : Bool) : Set ℝ :=
  if b then Ioi 0 else Iio 0

private theorem angularNativeHalfLine_convex (b : Bool) : Convex ℝ (angularNativeHalfLine b) := by
  cases b
  · exact convex_Iio _
  · exact convex_Ioi _

private theorem angularNativeHalfLine_exact_nonzero {b : Bool} {t : ℝ}
    (h : t∈angularNativeHalfLine b) : t≠0 := by
  cases b
  · exact ne_of_lt h
  · exact ne_of_gt h

private theorem angularNativeHalfLine_of_nonzero {t : ℝ} (h : t≠0) :
    ∃ b,t∈angularNativeHalfLine b := by
  rcases lt_or_gt_of_ne h with a|a
  · exact ⟨false,a⟩
  · exact ⟨true,a⟩

theorem a_true_angular_native_room_whose_original_obstructions_are_one_or_two_signed_axes_has_at_most_four_original_sectors
    (U : Set X) (p : X) (e : OpenPartialHomeomorph X E) (ep : p∈e.source) (two : Bool)
    (read : ∀q∈e.source,q∈U↔(e q).1≠0 ∧ (two=true→(e q).2≠0)) :
    Nonempty (ActualNativeAngularLocalSectorRoom U p) := by
  obtain ⟨δ,δ₀,hT⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source ep)
  let T := ball (e p) δ
  let O := e.source ∩ e ⁻¹' T
  let B (k : K) : Set E :=
    (angularNativeHalfLine k.1 ×ˢ (if two then angularNativeHalfLine k.2 else univ)) ∩ T
  let A (k : K) : Set X := e.symm '' B k
  have Bcv (k : K) : Convex ℝ (B k) := by
    have second : Convex ℝ (if two then angularNativeHalfLine k.2 else (univ : Set ℝ)) := by
      cases two
      · exact convex_univ
      · exact angularNativeHalfLine_convex k.2
    exact ((angularNativeHalfLine_convex k.1).prod second).inter (convex_ball _ _)
  have Bto (k : K) : B k⊆e.target := fun _ h=>hT h.2
  have Oo : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have center : p∈O := ⟨ep,mem_ball_self δ₀⟩
  refine ⟨⟨O,Oo,center,A,?_,?_,?_⟩⟩
  · intro k q hq
    obtain ⟨w,hw,rfl⟩ := hq
    have targetMem := Bto k hw
    apply (read _ (e.map_target targetMem)).2
    rw [e.right_inv targetMem]
    refine ⟨angularNativeHalfLine_exact_nonzero hw.1.1,?_⟩
    intro eq
    have second := hw.1.2
    rw [eq] at second
    exact angularNativeHalfLine_exact_nonzero second
  · intro k
    exact (Bcv k).isPreconnected.image _ (e.continuousOn_symm.mono (Bto k))
  · intro q hq
    obtain ⟨a,ha⟩ := angularNativeHalfLine_of_nonzero ((read q hq.1.1).1 hq.2).1
    have ex : ∃ b,(e q).2∈(if two then angularNativeHalfLine b else (univ : Set ℝ)) := by
      cases h : two
      · exact ⟨false,mem_univ _⟩
      · obtain ⟨b,hb⟩ := angularNativeHalfLine_of_nonzero (((read q hq.1.1).1 hq.2).2 h)
        exact ⟨b,hb⟩
    obtain ⟨b,hb⟩ := ex
    exact mem_iUnion.mpr ⟨(a,b),e q,⟨⟨ha,hb⟩,hq.1.2⟩,e.left_inv hq.1.1⟩

theorem the_same_compact_original_carrier_covered_by_local_finite_sector_rooms_has_only_finitely_many_actual_complement_faces
    [CompactSpace X] (U : Set X)
    (native : ∀p,Nonempty (ActualNativeAngularLocalSectorRoom U p)) :
    {F : Set X | ∃x∈U,F=connectedComponentIn U x}.Finite := by
  classical
  let R (p : X) := Classical.choice (native p)
  have C : (univ : Set X)⊆⋃ p,(R p).room :=
    fun p _=>mem_iUnion.mpr ⟨p,(R p).center⟩
  obtain ⟨P,hP⟩ := isCompact_univ.elim_finite_subcover (fun p=>(R p).room) (fun p=>(R p).open_room) C
  let F (j : ↥P × K) : Set X :=
    if h : ((R j.1.val).sector j.2).Nonempty then connectedComponentIn U h.choose else ∅
  apply (Set.finite_range F).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,h⟩ := mem_iUnion.mp (hP (mem_univ x))
  obtain ⟨hp,hxR⟩ := mem_iUnion.mp h
  obtain ⟨k,hk⟩ := mem_iUnion.mp ((R p).cover ⟨hxR,hx⟩)
  have ne : ((R p).sector k).Nonempty := ⟨x,hk⟩
  refine ⟨(⟨p,hp⟩,k),?_⟩
  rw [show F (⟨p,hp⟩,k)=connectedComponentIn U ne.choose from dif_pos ne]
  have m : x∈connectedComponentIn U ne.choose :=
    ((R p).preconnected k).subset_connectedComponentIn ne.choose_spec ((R p).inside k) hk
  exact connectedComponentIn_eq m

#print axioms a_true_angular_native_room_whose_original_obstructions_are_one_or_two_signed_axes_has_at_most_four_original_sectors
#print axioms the_same_compact_original_carrier_covered_by_local_finite_sector_rooms_has_only_finitely_many_actual_complement_faces
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
