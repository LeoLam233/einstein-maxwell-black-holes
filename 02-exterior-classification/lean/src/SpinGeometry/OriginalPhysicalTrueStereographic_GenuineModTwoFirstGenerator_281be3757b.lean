import C30RSeatSpin.OriginalPhysicalTwoOpenRoomsAndTwoActualOverlapPiecesPayOneGenuineFirstClassGenerator
import integration_tod3.SpinActualTheTwoNativeStereographicRoomsAndTheirOwnPuncturedOverlapMakeEachPhysicalAngularSphereSimplyConnected

/-! Actual singular H₁ of the real unit angular circle. The two
genuine opposite stereographic rooms have their exact real
intersection split by the one missing coordinate on the same line.
Each of the two open rays remains in this circle through the
original inverse stereographic chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4 WithLp
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

abbrev OriginalPhysicalCirclePlane := EuclideanSpace ℝ (Fin 2)
abbrev OriginalPhysicalCircleLine := EuclideanSpace ℝ (Fin 1)
abbrev OriginalPhysicalUnitCircle := sphere (0 : OriginalPhysicalCirclePlane) 1

theorem the_true_native_unit_circle_has_one_genuine_nonzero_first_cycle_spanning_all_mod_two_first_classes
    (p : OriginalPhysicalUnitCircle) : Nonempty (OriginalFirstCycleGenerator OriginalPhysicalUnitCircle) := by
  let Y := OriginalPhysicalUnitCircle
  let E := OriginalPhysicalCircleLine
  letI : Fact (Module.finrank ℝ OriginalPhysicalCirclePlane=1+1) := ⟨finrank_euclideanSpace_fin⟩
  let U : Set Y := (stereographic' 1 p).source
  let V : Set Y := (stereographic' 1 (-p)).source
  have Uname : U=({p}ᶜ : Set Y) := stereographic'_source p
  have Vname : V=({-p}ᶜ : Set Y) := stereographic'_source (-p)
  have pNe : p≠-p := ne_neg_of_mem_unit_sphere ℝ p
  have Uo : IsOpen U := (stereographic' 1 p).open_source
  have Vo : IsOpen V := (stereographic' 1 (-p)).open_source
  let f : U ≃ₜ E := EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism 1 p
  let fV : V ≃ₜ E := EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism 1 (-p)
  let w : U := ⟨-p,by rw [Uname]; exact pNe.symm⟩
  let m : E := f w
  let J (x : E) : Y := (f.symm x).val
  have Jopen : IsOpenMap J := Uo.isOpenMap_subtype_val.comp f.symm.isOpenMap
  have JC : Continuous J := continuous_subtype_val.comp f.symm.continuous
  have Jone : Injective J := Subtype.val_injective.comp f.symm.injective
  have Jm : J m=-p := congrArg Subtype.val (f.symm_apply_apply w)
  have Jsource (x : E) : J x∈U := (f.symm x).property
  have Jother (x : E) (hx : x≠m) : J x∈V := by
    rw [Vname]
    intro h
    exact hx (Jone (h.trans Jm.symm))
  let A₀ : Set E := {x | x 0<m 0}
  let B₀ : Set E := {x | m 0<x 0}
  let A := J '' A₀
  let B := J '' B₀
  have realC : Continuous (fun x : E=>x 0) := PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0
  have Ao : IsOpen A := Jopen _ (isOpen_lt realC continuous_const)
  have Bo : IsOpen B := Jopen _ (isOpen_lt continuous_const realC)
  have opp : A∪B=U∩V := by
    ext x
    constructor
    · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
      · exact ⟨Jsource _,Jother _ (fun eq=>(ne_of_lt hy) (congrArg (fun z : E=>z 0) eq))⟩
      · exact ⟨Jsource _,Jother _ (fun eq=>(ne_of_gt hy) (congrArg (fun z : E=>z 0) eq))⟩
    · rintro ⟨hx,hy⟩
      let y := f ⟨x,hx⟩
      have hyx : J y=x := congrArg Subtype.val (f.symm_apply_apply ⟨x,hx⟩)
      have ne : y 0≠m 0 := by
        intro h
        have e : y=m := by
          apply (PiLp.homeomorph 2 (fun _ : Fin 1=>ℝ)).injective
          funext k
          fin_cases k
          exact h
        rw [Vname,←hyx,e,Jm] at hy
        exact hy rfl
      rcases lt_or_gt_of_ne ne with ylt|ygt
      · exact Or.inl ⟨y,ylt,hyx⟩
      · exact Or.inr ⟨y,ygt,hyx⟩
  have sep : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x ax bx
    obtain ⟨a,ha,he⟩:=ax
    obtain ⟨b,hb,he'⟩:=bx
    have e := Jone (he.trans he'.symm)
    change a 0<m 0 at ha
    change m 0<b 0 at hb
    rw [e] at ha
    exact lt_asymm ha hb
  have both : U∪V=univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z=p
    · right
      rw [Vname,h]
      exact pNe
    · left
      rw [Uname]
      exact h
  have Acon : Convex ℝ A₀ := by
    intro x hx y hy a b ha hb s
    change a*x 0+b*y 0<m 0
    change x 0<m 0 at hx
    change y 0<m 0 at hy
    rcases lt_or_eq_of_le ha with l|l
    · have e : a*m 0+b*m 0=m 0 := by rw [←add_mul,s,one_mul]
      have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx l) (mul_le_mul_of_nonneg_left hy.le hb)
      rwa [e] at h
    · rw [←l,zero_add] at s
      rw [←l,s,zero_mul,one_mul,zero_add]
      exact hy
  have Bcon : Convex ℝ B₀ := by
    intro x hx y hy a b ha hb s
    change m 0<a*x 0+b*y 0
    change m 0<x 0 at hx
    change m 0<y 0 at hy
    rcases lt_or_eq_of_le ha with l|l
    · have e : a*m 0+b*m 0=m 0 := by rw [←add_mul,s,one_mul]
      have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx l) (mul_le_mul_of_nonneg_left hy.le hb)
      rwa [e] at h
    · rw [←l,zero_add] at s
      rw [←l,s,zero_mul,one_mul,zero_add]
      exact hy
  have Ane : A₀.Nonempty := ⟨WithLp.toLp 2 (fun _=>m 0-1),by change m 0-1<m 0; linarith⟩
  have Bne : B₀.Nonempty := ⟨WithLp.toLp 2 (fun _=>m 0+1),by change m 0<m 0+1; linarith⟩
  have Apath : IsPathConnected A := (Acon.isPathConnected Ane).image JC
  have Bpath : IsPathConnected B := (Bcon.isPathConnected Bne).image JC
  letI : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp Apath
  letI : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp Bpath
  letI : ContractibleSpace (univ : Set E) := (convex_univ : Convex ℝ (univ : Set E)).contractibleSpace ⟨0,mem_univ _⟩
  letI : ContractibleSpace E := (Homeomorph.Set.univ E).symm.contractibleSpace
  letI : SimplyConnectedSpace U := f.toHomotopyEquiv.simplyConnectedSpace
  letI : SimplyConnectedSpace V := fV.toHomotopyEquiv.simplyConnectedSpace
  exact the_two_actual_simply_connected_rooms_with_two_real_overlap_pieces_pay_one_nonzero_generator_of_all_true_first_classes
     U V A B Uo Vo Ao Bo both opp sep

#print axioms the_true_native_unit_circle_has_one_genuine_nonzero_first_cycle_spanning_all_mod_two_first_classes
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
