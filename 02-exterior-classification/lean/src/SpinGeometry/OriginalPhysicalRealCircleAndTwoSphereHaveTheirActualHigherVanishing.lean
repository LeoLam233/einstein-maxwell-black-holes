import C30RSeatSpin.OriginalPhysicalHigherAbsoluteMayerVietorisFillsTheSameGenuineCycles
import C30RSeatSpin.OriginalPhysicalUnitTwoSphereHasItsGenuineNonboundingModTwoTopGenerator

/-! Higher vanishing on the actual ordinary sphere uses its two
stereographic charts and the same ordinary puncture, independently
of the singular top representative already obtained below that degree. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4 WithLp
open scoped Topology
noncomputable section
set_option autoImplicit false

private theorem actualSphereOverlapReadsItsGenuinePuncturedChart
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : ℕ) [Fact (Module.finrank ℝ F=d+1)] (p : Metric.sphere (0:F) 1) :
    ∃ m : (EuclideanSpace ℝ (Fin d)),
      Nonempty (((stereographic' d p).source∩(stereographic' d (-p)).source : Set (Metric.sphere (0:F) 1)) ≃ₜ
        ({m}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) := by
  let U : Set (Metric.sphere (0:F) 1) := (stereographic' d p).source
  let V : Set (Metric.sphere (0:F) 1) := (stereographic' d (-p)).source
  have Uname : U=({p}ᶜ : Set (Metric.sphere (0:F) 1)) := stereographic'_source p
  have Vname : V=({-p}ᶜ : Set (Metric.sphere (0:F) 1)) := stereographic'_source (-p)
  let f : U ≃ₜ (EuclideanSpace ℝ (Fin d)) :=
    EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism d p
  have pNe : p≠-p := ne_neg_of_mem_unit_sphere ℝ p
  let w : U := ⟨-p,by rw [Uname]; exact pNe.symm⟩
  let m := f w
  let J (x : (EuclideanSpace ℝ (Fin d))) : (Metric.sphere (0:F) 1) := (f.symm x).val
  have Jm : J m=-p := congrArg Subtype.val (f.symm_apply_apply w)
  have Jone : Injective J := Subtype.val_injective.comp f.symm.injective
  let v₁ (x : (U∩V : Set (Metric.sphere (0:F) 1))) : U := ⟨x.val,x.property.1⟩
  have v₁c : Continuous v₁ := continuous_subtype_val.subtype_mk _
  have v₁v (x : (U∩V : Set (Metric.sphere (0:F) 1))) : f (v₁ x)≠m := by
    intro he
    have e : v₁ x=w := f.injective he
    have vv (y : (Metric.sphere (0:F) 1)) (v : y∈V) : y≠-p := by
      rw [Vname] at v
      exact v
    exact vv x.val x.property.2 (congrArg (fun y : U=>y.val) e)
  have wv (x : ({m}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) : J x.val∈V := by
    rw [Vname]
    intro j
    exact x.property (Jone (j.trans Jm.symm))
  refine ⟨m,⟨{
    toFun := fun x=>⟨f (v₁ x),v₁v x⟩
    invFun := fun x=>⟨J x.val,(f.symm x.val).property,wv x⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (f.continuous.comp v₁c).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (f.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  }⟩⟩
  · intro x
    apply Subtype.ext
    change (f.symm (f (v₁ x))).val=x.val
    exact congrArg (fun y : U=>y.val) (f.symm_apply_apply (v₁ x))
  · intro x
    apply Subtype.ext
    change f (f.symm x.val)=x.val
    exact f.apply_symm_apply x.val

private theorem the_actual_punctured_real_line_has_no_higher_singular_classes (m : OriginalPhysicalCircleLine) (n : ℕ) :
    OriginalAllCyclesFillInActualDegree ({m}ᶜ : Set OriginalPhysicalCircleLine) n := by
  let E := OriginalPhysicalCircleLine
  let X := ({m}ᶜ : Set E)
  let L : E →ₗ[ℝ] ℝ := {toFun:=fun x=>x 0,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  have LC : Continuous L := PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0
  have LJ : Injective L := by
    intro x y h
    apply (PiLp.homeomorph 2 (fun _ : Fin 1=>ℝ)).injective
    funext j
    fin_cases j
    exact h
  let A₀ : Set E := L ⁻¹' Iio (L m)
  let B₀ : Set E := L ⁻¹' Ioi (L m)
  let A : Set X := Subtype.val ⁻¹' A₀
  let B : Set X := Subtype.val ⁻¹' B₀
  have Ao : IsOpen A := (isOpen_Iio.preimage LC).preimage continuous_subtype_val
  have Bo : IsOpen B := (isOpen_Ioi.preimage LC).preimage continuous_subtype_val
  have cover : A∪B=univ := by
    apply eq_univ_of_forall
    intro x
    rcases lt_or_gt_of_ne (fun h=>x.property (LJ h)) with h|h
    · exact Or.inl h
    · exact Or.inr h
  have sep : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : L x.val<L m := hx
    have hy' : L m<L x.val := hy
    exact lt_asymm hx' hy'
  have ane : A₀.Nonempty := ⟨WithLp.toLp 2 (fun _=>m 0-1),by change m 0-1<m 0; linarith⟩
  have bne : B₀.Nonempty := ⟨WithLp.toLp 2 (fun _=>m 0+1),by change m 0<m 0+1; linarith⟩
  letI : ContractibleSpace A₀ := ((convex_Iio (L m)).linear_preimage L).contractibleSpace ane
  letI : ContractibleSpace B₀ := ((convex_Ioi (L m)).linear_preimage L).contractibleSpace bne
  have Ai (y : A₀) : y.val∈X := by
    intro h
    have t : L y.val<L m := y.property
    rw [h] at t
    exact lt_irrefl _ t
  have Bi (y : B₀) : y.val∈X := by
    intro h
    have t : L m<L y.val := y.property
    rw [h] at t
    exact lt_irrefl _ t
  let a : A ≃ₜ A₀ := {
    toFun:=fun x=>⟨x.val.val,x.property⟩
    invFun:=fun y=>⟨⟨y.val,Ai y⟩,y.property⟩
    left_inv:=fun x=>Subtype.ext (Subtype.ext rfl)
    right_inv:=fun y=>Subtype.ext rfl
    continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x : A=>x.property)
    continuous_invFun:=(continuous_subtype_val.subtype_mk Ai).subtype_mk (fun x : A₀=>x.property) }
  let b : B ≃ₜ B₀ := {
    toFun:=fun x=>⟨x.val.val,x.property⟩
    invFun:=fun y=>⟨⟨y.val,Bi y⟩,y.property⟩
    left_inv:=fun x=>Subtype.ext (Subtype.ext rfl)
    right_inv:=fun y=>Subtype.ext rfl
    continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x : B=>x.property)
    continuous_invFun:=(continuous_subtype_val.subtype_mk Bi).subtype_mk (fun x : B₀=>x.property) }
  letI : ContractibleSpace A := a.contractibleSpace
  letI : ContractibleSpace B := b.contractibleSpace
  obtain ⟨x,⟨hA⟩⟩:=id_nullhomotopic A
  obtain ⟨y,⟨hB⟩⟩:=id_nullhomotopic B
  exact two_actual_disjoint_open_subspaces_with_absent_positive_cycles_also_have_absent_positive_cycles_on_their_own_union A B Ao Bo cover sep n
    (the_actual_original_contraction_fills_every_genuine_positive_degree_singular_cycle x hA n)
    (the_actual_original_contraction_fills_every_genuine_positive_degree_singular_cycle y hB n)

private theorem a_true_unit_spheres_higher_singular_classes_are_paid_by_its_actual_punctured_stereographic_overlap
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : ℕ) [Fact (Module.finrank ℝ F=d+1)] (p : Metric.sphere (0:F) 1)
    (n : ℕ) (overlap : ∀ m : EuclideanSpace ℝ (Fin d),
      OriginalAllCyclesFillInActualDegree ({m}ᶜ : Set (EuclideanSpace ℝ (Fin d))) n) :
    OriginalAllCyclesFillInActualDegree (Metric.sphere (0:F) 1) (n+1) := by
  let Y := Metric.sphere (0:F) 1
  let U : Set Y := (stereographic' d p).source
  let V : Set Y := (stereographic' d (-p)).source
  let E := EuclideanSpace ℝ (Fin d)
  have Uname : U=({p}ᶜ : Set Y) := stereographic'_source p
  have Vname : V=({-p}ᶜ : Set Y) := stereographic'_source (-p)
  have pNe : p≠-p := ne_neg_of_mem_unit_sphere ℝ p
  have Uo : IsOpen U := (stereographic' d p).open_source
  have Vo : IsOpen V := (stereographic' d (-p)).open_source
  have cover : U∪V=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x=p
    · right
      rw [Vname,h]
      exact pNe
    · left
      rw [Uname]
      exact h
  let f : U ≃ₜ E :=
    EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism d p
  let g : V ≃ₜ E :=
    EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism d (-p)
  letI : ContractibleSpace (univ : Set E) :=
    (convex_univ : Convex ℝ (univ : Set E)).contractibleSpace ⟨0,mem_univ _⟩
  letI : ContractibleSpace E := (Homeomorph.Set.univ E).symm.contractibleSpace
  letI : ContractibleSpace U := f.contractibleSpace
  letI : ContractibleSpace V := g.contractibleSpace
  obtain ⟨x,⟨hU⟩⟩:=id_nullhomotopic U
  obtain ⟨y,⟨hV⟩⟩:=id_nullhomotopic V
  obtain ⟨m,⟨h⟩⟩:=actualSphereOverlapReadsItsGenuinePuncturedChart d p
  exact the_same_two_open_rooms_with_vanishing_and_their_actual_intersection_fill_all_higher_original_absolute_cycles
    U V Uo Vo cover n
    (the_actual_original_contraction_fills_every_genuine_positive_degree_singular_cycle x hU (n+1))
    (the_actual_original_contraction_fills_every_genuine_positive_degree_singular_cycle y hV (n+1))
    (a_genuine_homotopy_equivalence_preserves_vanishing_of_the_same_actual_positive_degree_singular_homology
      h.symm.toHomotopyEquiv n (overlap m))

theorem the_original_real_unit_circle_has_no_genuine_absolute_cycles_above_its_first_degree
    (n : ℕ) : OriginalAllCyclesFillInActualDegree OriginalPhysicalUnitCircle (n+1) := by
  letI : Fact (Module.finrank ℝ OriginalPhysicalCirclePlane=1+1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p,hp⟩:=exists_norm_eq OriginalPhysicalCirclePlane (show 0≤(1:ℝ) by norm_num)
  let p₀ : OriginalPhysicalUnitCircle := ⟨p,by simpa only [Metric.mem_sphere,dist_zero_right] using hp⟩
  exact a_true_unit_spheres_higher_singular_classes_are_paid_by_its_actual_punctured_stereographic_overlap
    1 p₀ n (fun m=>the_actual_punctured_real_line_has_no_higher_singular_classes m n)

theorem the_original_real_unit_two_sphere_has_no_genuine_absolute_cycles_above_its_second_degree
    (n : ℕ) : OriginalAllCyclesFillInActualDegree Angle (n+2) := by
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨by simp [SpaceModel]⟩
  obtain ⟨p,hp⟩:=exists_norm_eq SpaceModel (show 0≤(1:ℝ) by norm_num)
  let p₀ : Angle := ⟨p,by simpa only [Metric.mem_sphere,dist_zero_right] using hp⟩
  apply a_true_unit_spheres_higher_singular_classes_are_paid_by_its_actual_punctured_stereographic_overlap 2 p₀ (n+1)
  intro m
  let Q := Ioi (0:ℝ)
  letI : ContractibleSpace Q := (convex_Ioi (0:ℝ)).contractibleSpace ⟨1,mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1)⟩
  obtain ⟨H⟩:=ContractibleSpace.hequiv Q Unit
  let E := ((ContinuousMap.HomotopyEquiv.refl OriginalPhysicalUnitCircle).prodCongr H).trans
    (Homeomorph.prodUnique OriginalPhysicalUnitCircle Unit).toHomotopyEquiv
  let F := (originalPhysicalPuncturedPlanePolar m).toHomotopyEquiv.trans E
  exact a_genuine_homotopy_equivalence_preserves_vanishing_of_the_same_actual_positive_degree_singular_homology
    F.symm (n+1) (the_original_real_unit_circle_has_no_genuine_absolute_cycles_above_its_first_degree n)

#print axioms the_original_real_unit_circle_has_no_genuine_absolute_cycles_above_its_first_degree
#print axioms the_original_real_unit_two_sphere_has_no_genuine_absolute_cycles_above_its_second_degree
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
