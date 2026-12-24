import C30RSeatSpin.OriginalPhysicalTheSameFiniteFaceHeightPutsTheActualSignedAngularRoomsIntoTheTwoRealOpenHalvesR3
import C30RSeatSpin.OriginalPhysicalTheSameActualSignedCollarMovesItsWidenedPositiveHalfInwardAtTheUnchangedOriginalAnglesR3

/-! The second inward deformation is not an extra topological input.
It is the conjugate of the first by the actual height-double reflection,
which keeps the original material point and negates only its signed
normal coordinate. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {S : Type*} [TopologicalSpace S]

theorem the_original_finite_height_double_reflects_its_positive_inward_homotopy_to_the_actual_negative_open_half
    (b : S→ℝ) :
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let U : Set X := {x|-(1/2:ℝ)<s x}
    let V : Set X := {x|s x<(1/2:ℝ)}
    let P : Set X := {x|0<s x}
    let N : Set X := {x|s x<0}
    ∀ (pushP : C(U,P)),
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).Homotopy
        ((⟨Subtype.val,continuous_subtype_val⟩ : C(P,X)).comp pushP) →
      ∃ pushN : C(V,N), Nonempty
        ((⟨Subtype.val,continuous_subtype_val⟩ : C(V,X)).Homotopy
        ((⟨Subtype.val,continuous_subtype_val⟩ : C(N,X)).comp pushN)) := by
  intro X s U V P N pushP Hp
  let ρ := actualSpinTrueCompactHeightDoubleReflection b
  have sm (x : X) : s (ρ x) = -s x := rfl
  have sn (x : X) : s (ρ.symm x) = -s x := rfl
  have qmem (x : V) : ρ x.val∈U := by
    change -(1/2:ℝ)<s (ρ x.val)
    rw [sm]
    have hz : s x.val<(1/2:ℝ) := x.property
    linarith only [hz]
  let q : C(V,U) := ⟨fun x=>⟨ρ x.val,qmem x⟩,
    (ρ.continuous.comp continuous_subtype_val).subtype_mk qmem⟩
  have rmem (x : P) : ρ.symm x.val∈N := by
    change s (ρ.symm x.val)<0
    rw [sn]
    exact neg_lt_zero.mpr x.property
  let r : C(P,N) := ⟨fun x=>⟨ρ.symm x.val,rmem x⟩,
    (ρ.symm.continuous.comp continuous_subtype_val).subtype_mk rmem⟩
  let pushN : C(V,N) := r.comp (pushP.comp q)
  let F : unitInterval×V→X := fun z=>ρ.symm (Hp (z.1,q z.2))
  have Fc : Continuous F := ρ.symm.continuous.comp
    (Hp.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd)))
  have start (x : V) : F (0,x)=x.val := by
    have e : Hp (0,q x)=(q x).val := Hp.map_zero_left (q x)
    change ρ.symm (Hp (0,q x))=x.val
    rw [e]
    exact ρ.symm_apply_apply x.val
  have finish (x : V) : F (1,x)=(pushN x).val := by
    have e : Hp (1,q x)=(pushP (q x)).val := Hp.map_one_left (q x)
    exact congrArg ρ.symm e
  exact ⟨pushN,⟨⟨⟨F,Fc⟩,start,finish⟩⟩⟩


variable {Ω I : Type*} [T2Space S] [TopologicalSpace Ω] [CompactSpace Ω] [Fintype I]

theorem the_same_finite_material_collars_of_the_actual_height_double_pay_both_inward_halves_and_their_entire_disjoint_original_angular_overlap
    (Y : I→Type*) [∀i,TopologicalSpace (Y i)]
    (U : I→Set S) (uo : ∀i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀i,0<a i)
    (small : ∀i,2*a i<L i) (sep : Pairwise fun i j=>Disjoint (U i) (U j))
    (orig : ∀i,U i≃ₜΩ×Ico (0:ℝ) (L i))
    (room : ∀i,U i≃ₜY i×Ico (0:ℝ) (L i))
    (radius : ∀i x,(orig i x).2.val=(room i x).2.val) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a orig
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let Uplus : Set X := {x|-(1/2:ℝ)<s x}
    let Uminus : Set X := {x|s x<(1/2:ℝ)}
    let Pos : Set X := {x|0<s x}
    let Neg : Set X := {x|s x<0}
    IsOpen Uplus ∧ IsOpen Uminus ∧ Uplus∪Uminus=univ ∧
    ∃ (W : I→Set (↥(Uplus∩Uminus : Set X))),
      (∀i,IsOpen (W i)) ∧ Pairwise (fun i j=>Disjoint (W i) (W j)) ∧
      (∀x,∃i,x∈W i) ∧
      ∃ (J : ∀i,(W i)≃ₜY i×Ioo (-(1/2:ℝ)) (1/2))
        (p : C(Uplus,Pos)) (n : C(Uminus,Neg)),
        Nonempty ((⟨Subtype.val,continuous_subtype_val⟩ : C(Uplus,X)).Homotopy
          ((⟨Subtype.val,continuous_subtype_val⟩ : C(Pos,X)).comp p)) ∧
        Nonempty ((⟨Subtype.val,continuous_subtype_val⟩ : C(Uminus,X)).Homotopy
          ((⟨Subtype.val,continuous_subtype_val⟩ : C(Neg,X)).comp n)) ∧
        ∀ i x, (J i x).2.val=s x.val.val ∧
          ∃ h : actualSpinProjectCompactHeightDouble b x.val.val∈U i,
            (J i x).1=(room i ⟨actualSpinProjectCompactHeightDouble b x.val.val,h⟩).1 := by
  intro b X s Uplus Uminus Pos Neg
  obtain ⟨pu,mu,all,W,openW,disj,cover,J,read⟩ :=
    the_same_original_finite_face_height_gives_two_actual_open_halves_whose_overlap_is_the_disjoint_union_of_their_own_signed_material_angular_rooms
      Y U uo L a ap small sep orig room radius
  have sc : Continuous s := continuous_snd.comp continuous_subtype_val
  obtain ⟨p,⟨hp⟩⟩ :=
    the_true_signed_finite_collar_has_one_inward_homotopy_to_the_unchanged_original_positive_open_half_at_the_same_angles
      s sc W openW disj cover J (fun i x=>(read i x).1)
  obtain ⟨n,hn⟩ :=
    the_original_finite_height_double_reflects_its_positive_inward_homotopy_to_the_actual_negative_open_half b p hp
  exact ⟨pu,mu,all,W,openW,disj,cover,J,p,n,⟨hp⟩,hn,read⟩

#print axioms the_same_finite_material_collars_of_the_actual_height_double_pay_both_inward_halves_and_their_entire_disjoint_original_angular_overlap
#print axioms the_original_finite_height_double_reflects_its_positive_inward_homotopy_to_the_actual_negative_open_half
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

