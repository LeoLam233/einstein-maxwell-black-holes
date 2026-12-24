import C30RSeatSpin.OriginalPhysicalTheSameFiniteFaceHeightPutsTheActualSignedAngularRoomsIntoTheTwoRealOpenHalvesR3

/-! The signed products initially stated on the overlap of the two
widened open halves are the actual open collar rooms of the original
physical double. Removing the duplicate subtypes does not move a point,
change its material angle, or change its signed normal. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology Tod4 SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

private def sameTwoOpenSubtypeRooms
    {X : Type*} [TopologicalSpace X] {B : Set X} (W : Set B) :
    W≃ₜ ((Subtype.val : B→X) '' W) := by
  let V := (Subtype.val : B→X) '' W
  have inner (x : V) : (x : X)∈B := by
    obtain ⟨p,_hp,e⟩ := x.property
    exact e ▸ p.property
  have look (x : V) : (⟨x.val,inner x⟩ : B)∈W := by
    obtain ⟨p,hp,e⟩ := x.property
    rwa [show (⟨x.val,inner x⟩ : B)=p from Subtype.ext e.symm]
  exact {
    toFun:=fun x=>⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
    invFun:=fun x=>⟨⟨x.val,inner x⟩,look x⟩
    left_inv:=fun x=>Subtype.ext (Subtype.ext rfl)
    right_inv:=fun x=>Subtype.ext rfl
    continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _ }

variable {S Ω I : Type*} [TopologicalSpace S] [T2Space S]
  [TopologicalSpace Ω] [CompactSpace Ω] [Fintype I]

theorem the_same_true_finite_half_overlap_registers_its_actual_signed_angular_products_as_open_rooms_of_the_original_double
    (Y : I→Type*) [∀i,TopologicalSpace (Y i)]
    (U : I→Set S) (uo : ∀i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀i,0<a i)
    (small : ∀i,2*a i<L i) (sep : Pairwise fun i j=>Disjoint (U i) (U j))
    (C : ∀i,U i≃ₜΩ×Ico (0:ℝ) (L i))
    (D : ∀i,U i≃ₜY i×Ico (0:ℝ) (L i))
    (radius : ∀i x,(C i x).2.val=(D i x).2.val) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a C
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    ∃ V : I→Set X,(∀i,IsOpen (V i)) ∧ Pairwise (fun i j=>Disjoint (V i) (V j)) ∧
      (∀x,s x∈Ioo (-(1/2:ℝ)) (1/2) → ∃i,x∈V i) ∧
      ∃ J : ∀i,V i≃ₜY i×Ioo (-(1/2:ℝ)) (1/2),
        ∀ i x,(J i x).2.val=s x.val ∧
          ∃ h : actualSpinProjectCompactHeightDouble b x.val∈U i,
            (J i x).1=(D i ⟨actualSpinProjectCompactHeightDouble b x.val,h⟩).1 := by
  classical
  intro b X s
  let P : Set X := {x|-(1/2:ℝ)<s x}
  let N : Set X := {x|s x<(1/2:ℝ)}
  let B := P∩N
  obtain ⟨po,no,_both,W,wo,ws,wcover,J,jread⟩ :=
    the_same_original_finite_face_height_gives_two_actual_open_halves_whose_overlap_is_the_disjoint_union_of_their_own_signed_material_angular_rooms
      Y U uo L a ap small sep C D radius
  let V (i : I) : Set X := (Subtype.val : B→X) '' W i
  let E (i : I) : W i≃ₜ V i := sameTwoOpenSubtypeRooms (W i)
  have er (i : I) (x : V i) : ((E i).symm x).val.val=x.val := rfl
  have openV (i : I) : IsOpen (V i) :=
    (po.inter no).isOpenEmbedding_subtypeVal.isOpenMap _ (wo i)
  have disj : Pairwise (fun i j=>Disjoint (V i) (V j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro y ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    have e : u=v := Subtype.ext (eu.trans ev.symm)
    exact Set.disjoint_left.mp (ws ne) hu (e.symm ▸ hv)
  have whole (x : X) (h : s x∈Ioo (-(1/2:ℝ)) (1/2)) : ∃i,x∈V i := by
    let q : B := ⟨x,h⟩
    obtain ⟨i,hi⟩ := wcover q
    exact ⟨i,⟨q,hi,rfl⟩⟩
  let J' (i : I) := (E i).symm.trans (J i)
  refine ⟨V,openV,disj,whole,J',?_⟩
  intro i x
  obtain ⟨rad,h,ang⟩ := jread i ((E i).symm x)
  refine ⟨?_,?_,?_⟩
  · exact rad.trans (congrArg s (er i x))
  · exact h
  · exact ang

#print axioms the_same_true_finite_half_overlap_registers_its_actual_signed_angular_products_as_open_rooms_of_the_original_double
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
