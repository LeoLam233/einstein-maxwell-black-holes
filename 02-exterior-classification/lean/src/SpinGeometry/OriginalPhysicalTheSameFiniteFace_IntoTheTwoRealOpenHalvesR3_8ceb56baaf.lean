import C30RSeatSpin.OriginalPhysicalTheSameFiniteSignedNormalProductsBuildAllGenuineSphericalSpinRoomsWithoutReplacingTheirAnglesR2

/-! The same compact face height gives two widened open halves. Their
overlap has the original positive product coordinates with the signed
normal interval filled in. The old topological parametrization is used
only to check the already chosen height; it is not differentiated. Each
actual angular type stays unchanged and need not be identified smoothly
with a round sphere. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Tod4 SpinEnd
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30r_same_physical_boundary_profile_is_below_half_exactly_at_its_real_small_radius
    (a : ℝ) (ap : 0<a) (r : ℝ) :
    actualSpinOnePhysicalBoundaryHeightProfile a r<1/2 ↔ r<a := by
  have p : 0<2*a := by positivity
  constructor
  · intro narrow
    by_contra nr
    let θ := Real.smoothTransition (r/a-1)
    have θn : 0≤θ := Real.smoothTransition.nonneg _
    have θu : θ≤1 := Real.smoothTransition.le_one _
    have rz : (1/2:ℝ)≤r/(2*a) := (le_div_iff₀ p).2 (by linarith only [le_of_not_gt nr])
    have mul := mul_le_mul_of_nonneg_left rz (sub_nonneg.mpr θu)
    change (1-θ)*(r/(2*a))+θ<1/2 at narrow
    linarith only [narrow,mul,θn]
  · intro hr
    rw [(actual_spin_the_original_boundary_height_profile_is_smooth_and_linear_near_its_true_face a ap).2.1 r hr.le]
    exact (div_lt_iff₀ p).2 (by linarith only [hr])

variable {S Ω I : Type*} [TopologicalSpace S] [T2Space S]
  [TopologicalSpace Ω] [CompactSpace Ω] [Fintype I]

theorem the_same_original_finite_face_height_gives_two_actual_open_halves_whose_overlap_is_the_disjoint_union_of_their_own_signed_material_angular_rooms
    (Y : I→Type*) [∀i,TopologicalSpace (Y i)]
    (U : I→Set S) (uo : ∀i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀i,0<a i)
    (small : ∀i,2*a i<L i) (sep : Pairwise fun i j=>Disjoint (U i) (U j))
    (C : ∀i,U i≃ₜΩ×Ico (0:ℝ) (L i))
    (D : ∀i,U i≃ₜY i×Ico (0:ℝ) (L i))
    (radius : ∀i x,(C i x).2.val=(D i x).2.val) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a C
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let Uplus : Set X := {x|-(1/2:ℝ)<s x}
    let Uminus : Set X := {x|s x<(1/2:ℝ)}
    IsOpen Uplus ∧ IsOpen Uminus ∧ Uplus∪Uminus=univ ∧
    ∃ (W : I→Set (↥(Uplus∩Uminus : Set X))),
      (∀i,IsOpen (W i)) ∧ Pairwise (fun i j=>Disjoint (W i) (W j)) ∧
      (∀x,∃i,x∈W i) ∧
      ∃ J : ∀i,(W i)≃ₜY i×Ioo (-(1/2:ℝ)) (1/2),
        ∀ i x, (J i x).2.val=s x.val.val ∧
          ∃ h : actualSpinProjectCompactHeightDouble b x.val.val∈U i,
            (J i x).1=(D i ⟨actualSpinProjectCompactHeightDouble b x.val.val,h⟩).1 := by
  classical
  intro b X s Uplus Uminus
  let B := Uplus∩Uminus
  let H (i : I) := actualSpinOneOriginalCompactBoundaryHeight (U i) (L i) (a i) (C i)
  have offAt (i : I) (x : S) (hx : x∉U i) : H i x=1 := by
    unfold H actualSpinOneOriginalCompactBoundaryHeight
    rw [dif_neg hx]
  have onAt (i : I) (x : U i) :
      H i x.val=actualSpinOnePhysicalBoundaryHeightProfile (a i) (D i x).2.val := by
    unfold H actualSpinOneOriginalCompactBoundaryHeight
    rw [dif_pos x.property,radius i x]
  have onRoomAt (i : I) (x : S) (hx : x∈U i) : b x=H i x := by
    change 1-Finset.univ.sum (fun j : I=>1-H j x)=H i x
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ ji
      have notj : x∉U j := fun h=>Set.disjoint_left.mp (sep ji) h hx
      rw [offAt j x notj,sub_self]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have off (x : S) (hx : ∀i,x∉U i) : b x=1 := by
    change 1-Finset.univ.sum (fun j : I=>1-H j x)=1
    rw [Finset.sum_eq_zero (fun i _=>by rw [offAt i x (hx i),sub_self]),sub_zero]
  let V (i : I) := actualSpinTrueSmallerOriginalBoundaryRoom (U i) (L i) (a i) (D i)
  have Vopen (i : I) : IsOpen (V i) :=
    (actual_spin_the_true_smaller_original_boundary_room_is_open_and_has_only_points_of_the_same_old_collar
      (U i) (uo i) (L i) (a i) (D i)).1
  have sub (i : I) : V i⊆U i :=
    (actual_spin_the_true_smaller_original_boundary_room_is_open_and_has_only_points_of_the_same_old_collar
      (U i) (uo i) (L i) (a i) (D i)).2
  have short (x : S) : b x<1/2 ↔∃ i,x∈V i := by
    constructor
    · intro hx
      by_cases existsRoom : ∃i,x∈U i
      · obtain ⟨i,xi⟩ := existsRoom
        rw [onRoomAt i x xi,onAt i ⟨x,xi⟩] at hx
        exact ⟨i,⟨⟨x,xi⟩,(c30r_same_physical_boundary_profile_is_below_half_exactly_at_its_real_small_radius
          (a i) (ap i) _).mp hx,rfl⟩⟩
      · have notU (i : I) : x∉U i := fun hi=>existsRoom ⟨i,hi⟩
        rw [off x notU] at hx
        norm_num at hx
    · rintro ⟨i,⟨y,hy,e⟩⟩
      rw [←e,onRoomAt i y.val y.property,onAt i y]
      exact (c30r_same_physical_boundary_profile_is_below_half_exactly_at_its_real_small_radius
        (a i) (ap i) _).mpr hy
  have width (i : I) : a i<L i := by linarith only [ap i,small i]
  let E := fun i=>actualSpinTheSameRescaledOriginalBoundaryProduct (U i) (L i) (a i)
    (ap i) (width i) (D i)
  have er (i : I) (x : V i) : (E i x).2.val=b x.val := by
    let xu := sub i x.property
    obtain ⟨y,ry,eq⟩ := x.property
    have eqx : (⟨x.val,xu⟩ : U i)=y := Subtype.ext eq.symm
    have smallR : (D i ⟨x.val,xu⟩).2.val<a i := by rwa [eqx]
    have Eread := (actual_spin_the_smaller_boundary_product_uses_the_original_angle_and_the_exact_normalization_of_the_very_same_old_cut
      (U i) (L i) (a i) (ap i) (width i) (D i) x xu).2
    rw [onRoomAt i x.val xu,onAt i ⟨x.val,xu⟩,
      (actual_spin_the_original_boundary_height_profile_is_smooth_and_linear_near_its_true_face _ (ap i)).2.1 _ smallR.le]
    exact Eread
  let N (i : I) := actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b (V i)
  let W (i : I) : Set B := Subtype.val ⁻¹' N i
  have ab (x : X) : |s x|=b (actualSpinProjectCompactHeightDouble b x) := x.property
  have roomSub (i : I) : N i⊆B := by
    intro x hx
    have m := (short (actualSpinProjectCompactHeightDouble b x)).2 ⟨i,hx⟩
    change -(1/2:ℝ)<s x ∧ s x<1/2
    exact abs_lt.mp ((ab x).symm ▸ m)
  have ct : Continuous s := continuous_snd.comp continuous_subtype_val
  have pOpen : IsOpen Uplus := isOpen_lt continuous_const ct
  have mOpen : IsOpen Uminus := isOpen_lt ct continuous_const
  have covers : Uplus∪Uminus=univ := by
    apply eq_univ_of_forall
    intro x
    change -(1/2:ℝ)<s x ∨ s x<1/2
    by_cases hp : -(1/2:ℝ)<s x
    · exact Or.inl hp
    · exact Or.inr (lt_of_le_of_lt (le_of_not_gt hp) (by norm_num))
  have Wo (i : I) : IsOpen (W i) :=
    (actual_spin_the_genuine_crossing_room_is_open_in_the_same_real_double b (V i) (Vopen i)).preimage
      continuous_subtype_val
  have Ws : Pairwise (fun i j=>Disjoint (W i) (W j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact Set.disjoint_left.mp (sep ne) (sub i hi) (sub j hj)
  have Wc (x : B) : ∃i,x∈W i := by
    have m : |s x.val|<(1/2:ℝ) := abs_lt.mpr x.property
    rw [ab] at m
    exact (short _).mp m
  let Eroom (i : I) : (W i)≃ₜ(N i) :=
    { toFun:=fun x=>⟨x.val.val,x.property⟩
      invFun:=fun x=>⟨⟨x.val,roomSub i x.property⟩,x.property⟩
      left_inv:=fun x=>Subtype.ext (Subtype.ext rfl)
      right_inv:=fun x=>Subtype.ext rfl
      continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let J := fun i=>(Eroom i).trans (actualSpinTrueSignedCompactDoubleCrossingProduct b (V i) (1/2) (E i) (er i))
  refine ⟨pOpen,mOpen,covers,W,Wo,Ws,Wc,J,?_⟩
  intro i x
  have xV : actualSpinProjectCompactHeightDouble b x.val.val∈V i := x.property
  let original : V i := ⟨actualSpinProjectCompactHeightDouble b x.val.val,xV⟩
  have H := actual_spin_the_true_signed_crossing_chart_reads_the_same_angular_label_and_signed_physical_height_on_every_point
    b (V i) (1/2) (E i) (er i) (Eroom i x)
  refine ⟨H.2,sub i xV,?_⟩
  exact H.1.trans (actual_spin_the_smaller_boundary_product_uses_the_original_angle_and_the_exact_normalization_of_the_very_same_old_cut
    (U i) (L i) (a i) (ap i) (width i) (D i) original (sub i xV)).1

#print axioms the_same_original_finite_face_height_gives_two_actual_open_halves_whose_overlap_is_the_disjoint_union_of_their_own_signed_material_angular_rooms
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
