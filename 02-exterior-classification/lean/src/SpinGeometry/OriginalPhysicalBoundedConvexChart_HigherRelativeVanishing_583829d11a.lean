import C30RSeatSpin.OriginalPhysicalRealCircleAndTwoSphereHaveTheirActualHigherVanishing
import C30RSeatSpin.OriginalPhysicalRelativeMayerVietorisDetectsActualClassesOnTwoClosedSupports

/-! The genuine Euclidean local support calculation above degree three.
The complement of a nonempty compact convex physical chart support
deforms radially to the same actual unit sphere, using only the
star-shaped lines of that support. Its actual singular higher classes
therefore vanish and the same relative chains fill in the model room. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4
open scoped Topology unitInterval
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

private theorem originalRelativeHighDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀ c : ZMod 2,c+c=0 by decide) _

theorem actual_higher_relative_classes_fill_if_the_same_absolute_room_and_its_real_relative_subspace_fill
    (B : Set X) (n : ℕ)
    (hX : OriginalAllCyclesFillInActualDegree X (n+1))
    (hB : OriginalAllCyclesFillInActualDegree B n) :
    OriginalActualRelativeDegreeAllBound B (n+1) := by
  intro z hz
  let f : C(B,X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨a,ha⟩:=hz
  have da : originalStandardDegreeBoundary B n a=0 := by
    apply nativeChainPush_injective f Subtype.val_injective n
    rw [map_zero,←original_standard_degree_boundary_pushes_each_same_real_face]
    change originalStandardDegreeBoundary X n (nativeSubspacePush B (n+1) a)=0
    rw [ha,original_standard_degree_two_successive_boundaries_are_zero]
  obtain ⟨b,hb⟩:=hB a da
  let C := nativeChainPush f (n+2) b
  have dC : originalStandardDegreeBoundary X (n+1) C=originalStandardDegreeBoundary X (n+1) z := by
    change originalStandardDegreeBoundary X (n+1) (nativeChainPush f (n+2) b)=_
    rw [original_standard_degree_boundary_pushes_each_same_real_face,hb]
    exact ha
  have cl : originalStandardDegreeBoundary X (n+1) (z+C)=0 := by
    rw [map_add,dC,originalRelativeHighDoubleZero]
  obtain ⟨w,dw⟩:=hX (z+C) cl
  refine ⟨w,?_⟩
  change z+originalStandardDegreeBoundary X (n+2) w∈_
  rw [dw]
  have zc : z+(z+C)=C := by rw [←add_assoc,originalRelativeHighDoubleZero,zero_add]
  rw [zc]
  exact ⟨b,rfl⟩

theorem the_complement_of_a_true_bounded_convex_spatial_support_deforms_onto_its_own_round_angular_link
    (A : Set SpaceModel) (cvx : Convex ℝ A) (p : SpaceModel) (hp : p∈A)
    (R : ℝ) (Rpos : 0<R) (out : A⊆Metric.ball p R) :
    ∃ F : ContinuousMap.HomotopyEquiv (Aᶜ : Set SpaceModel) Angle,
      ∀ x : (Aᶜ : Set SpaceModel),(F.toFun x).val=‖x.val-p‖⁻¹ • (x.val-p) := by
  let V := (Aᶜ : Set SpaceModel)
  have nz (x : V) : x.val-p≠0 := by
    intro h
    exact x.property ((sub_eq_zero.mp h).symm ▸ hp)
  have np (x : V) : 0<‖x.val-p‖ := norm_pos_iff.mpr (nz x)
  have VC : Continuous (fun x : V=>x.val-p) := continuous_subtype_val.sub continuous_const
  have Fn (x : V) : ‖x.val-p‖⁻¹ • (x.val-p)∈Angle := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (np x).le),inv_mul_cancel₀ (np x).ne']
  have fC : Continuous (fun x : V=>‖x.val-p‖⁻¹ • (x.val-p)) :=
    (VC.norm.inv₀ (fun x=>(np x).ne')).smul VC
  let f : C(V,Angle) := ⟨fun x=>⟨‖x.val-p‖⁻¹ • (x.val-p),Fn x⟩,fC.subtype_mk Fn⟩
  have jt (y : Angle) : p+R • y.val∈V := by
    intro h
    have H := out h
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg Rpos.le,angle_unit,mul_one] at H
    exact lt_irrefl _ H
  have jC : Continuous (fun y : Angle=>p+R • y.val) := by
    exact (continuous_const : Continuous (fun _ : Angle=>p)).add
      ((continuous_const : Continuous (fun _ : Angle=>R)).smul continuous_subtype_val)
  let j : C(Angle,V) := ⟨fun y=>⟨p+R • y.val,jt y⟩,jC.subtype_mk jt⟩
  have right : f.comp j=ContinuousMap.id Angle := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    change ‖p+R • y.val-p‖⁻¹ • (p+R • y.val-p)=y.val
    have Ny : ‖R • y.val‖=R := by rw [norm_smul,Real.norm_of_nonneg Rpos.le,angle_unit,mul_one]
    rw [add_sub_cancel_left,Ny,smul_smul,inv_mul_cancel₀ Rpos.ne',one_smul]
  let W := unitInterval×V
  let c (u : W) : ℝ := (1-u.1.val)*(R/‖u.2.val-p‖)+u.1.val
  let k (u : W) : SpaceModel := p+c u • (u.2.val-p)
  have stay (u : W) : k u∉A := by
    intro close
    let a := ‖u.2.val-p‖
    let t := u.1.val
    have ap : 0<a := np u.2
    have t₀ : 0≤t := u.1.property.1
    have t₁ : t≤1 := u.1.property.2
    have cp : 0≤c u := add_nonneg (mul_nonneg (sub_nonneg.mpr t₁) (div_nonneg Rpos.le ap.le)) t₀
    by_cases large : R≤a
    · have N : ‖k u-p‖=(1-t)*R+t*a := by
        change ‖p+c u • (u.2.val-p)-p‖=_
        rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg cp]
        change ((1-t)*(R/a)+t)*a=_
        rw [add_mul,mul_assoc,div_mul_cancel₀ R ap.ne']
      have H := out close
      rw [Metric.mem_ball,dist_eq_norm,N] at H
      have L : R≤(1-t)*R+t*a := by
        calc
          R=(1-t)*R+t*R := by ring
          _≤_ := add_le_add le_rfl (mul_le_mul_of_nonneg_left large t₀)
      exact (not_lt_of_ge L) H
    · have ce : 1≤c u := by
        change 1≤(1-t)*(R/a)+t
        calc
          1=(1-t)*1+t := by ring
          _≤_ := add_le_add (mul_le_mul_of_nonneg_left ((one_le_div ap).2 (le_of_lt (lt_of_not_ge large))) (sub_nonneg.mpr t₁)) le_rfl
      have cpos : 0<c u := lt_of_lt_of_le zero_lt_one ce
      have ci₀ : 0≤(c u)⁻¹ := inv_nonneg.mpr cp
      have ci₁ : (c u)⁻¹≤1 := by rw [←one_div]; exact (div_le_one cpos).2 ce
      have curve : (1-(c u)⁻¹) • p+(c u)⁻¹ • k u=u.2.val := by
        dsimp only [k]
        rw [smul_add,smul_smul,inv_mul_cancel₀ cpos.ne',one_smul,←add_assoc,←add_smul,sub_add_cancel,one_smul]
        abel
      have H := cvx hp close (sub_nonneg.mpr ci₁) ci₀ (sub_add_cancel 1 (c u)⁻¹)
      exact u.2.property (curve ▸ H)
  have cC : Continuous c := by
    let tC : Continuous (fun u : W=>u.1.val) := continuous_subtype_val.comp continuous_fst
    let aC : Continuous (fun u : W=>‖u.2.val-p‖) := VC.norm.comp continuous_snd
    exact ((continuous_const.sub tC).mul (continuous_const.div aC (fun u=>(np u.2).ne'))).add tC
  have kC : Continuous k := continuous_const.add (cC.smul (VC.comp continuous_snd))
  let H : (j.comp f).Homotopy (ContinuousMap.id V) := {
    toFun:=fun u=>⟨k u,stay u⟩
    continuous_toFun:=kC.subtype_mk _
    map_zero_left:=by
      intro x
      apply Subtype.ext
      change p+((1-(0:ℝ))*(R/‖x.val-p‖)+0) • (x.val-p)=p+R • (‖x.val-p‖⁻¹ • (x.val-p))
      simp only [sub_zero,one_mul,add_zero,div_eq_mul_inv,smul_smul]
    map_one_left:=by
      intro x
      apply Subtype.ext
      change p+((1-(1:ℝ))*(R/‖x.val-p‖)+1) • (x.val-p)=x.val
      simp only [sub_self,zero_mul,zero_add,one_smul]
      abel }
  refine ⟨⟨f,j,⟨H⟩,?_⟩,fun _=>rfl⟩
  rw [right]

theorem the_original_cartesian_pair_has_no_genuine_relative_classes_above_three_on_any_true_bounded_convex_support
    (A : Set SpaceModel) (cvx : Convex ℝ A) (p : SpaceModel) (hp : p∈A)
    (R : ℝ) (Rpos : 0<R) (out : A⊆Metric.ball p R) (n : ℕ) :
    OriginalActualRelativeDegreeAllBound Aᶜ (n+3) := by
  obtain ⟨F,_⟩:=the_complement_of_a_true_bounded_convex_spatial_support_deforms_onto_its_own_round_angular_link A cvx p hp R Rpos out
  let E := SpaceModel
  letI : ContractibleSpace (univ : Set E) :=
    (convex_univ : Convex ℝ (univ : Set E)).contractibleSpace ⟨0,mem_univ _⟩
  letI : ContractibleSpace E := (Homeomorph.Set.univ E).symm.contractibleSpace
  obtain ⟨a,⟨H⟩⟩:=id_nullhomotopic E
  exact actual_higher_relative_classes_fill_if_the_same_absolute_room_and_its_real_relative_subspace_fill Aᶜ (n+2)
    (the_actual_original_contraction_fills_every_genuine_positive_degree_singular_cycle a H (n+3))
    (a_genuine_homotopy_equivalence_preserves_vanishing_of_the_same_actual_positive_degree_singular_homology
      F.symm (n+2) (the_original_real_unit_two_sphere_has_no_genuine_absolute_cycles_above_its_second_degree n))

#print axioms actual_higher_relative_classes_fill_if_the_same_absolute_room_and_its_real_relative_subspace_fill
#print axioms the_original_cartesian_pair_has_no_genuine_relative_classes_above_three_on_any_true_bounded_convex_support
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
