import C30RSeatSpin.OriginalPhysicalChartBallRelativeToItsTruePunctureHasVanishingSecondHomology
import C30RSeatSpin.OriginalTruncatedCoreActualHalfSpaceManifold

/-! Put the already checked local singular calculation on an actual
open room of the same old compact core. At an interior point the actual
half-space chart can be shrunk to a full Euclidean ball without moving
the point. Excision removes only the complement of that original room. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4 CategoryTheory Limits
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

universe u v
variable {X : Type u} [TopologicalSpace X] [T1Space X]

theorem the_actual_local_cartesian_room_computes_the_original_relative_second_group_at_its_same_physical_point
    (U : Set X) (Uo : IsOpen U) (p : X) (hp : p∈U)
    (q : SpaceModel) (r : ℝ) (hr : 0<r) (χ : U ≃ₜ Metric.ball q r)
    (center : χ ⟨p,hp⟩=⟨q,Metric.mem_ball_self hr⟩) :
    IsZero (originalRelativeSingularH2 ({p}ᶜ : Set X)) := by
  let B := ({p}ᶜ : Set X)
  let Z := Uᶜ
  let W := Zᶜ
  have Zo : IsClosed Z := Uo.isClosed_compl
  have Bo : IsOpen B := isClosed_singleton.isOpen_compl
  have included : Z⊆interior B := by
    rw [Bo.interior_eq]
    intro x hx
    change x≠p
    intro t
    exact hx (t.symm ▸ hp)
  let E : W ≃ₜ Metric.ball q r := (Homeomorph.setCongr (compl_compl U)).trans χ
  let p₀ : W := ⟨p,by change p∈Uᶜᶜ; rw [compl_compl]; exact hp⟩
  let q₀ : Metric.ball q r := ⟨q,Metric.mem_ball_self hr⟩
  have Ec : E p₀=q₀ := center
  let V : Set W := Subtype.val ⁻¹' B
  let R : Set (Metric.ball q r) := {q₀}ᶜ
  have Hto (z : V) : E z.val∈R := by
    change E z.val≠q₀
    intro e
    have eq := congrArg Subtype.val (E.injective (e.trans Ec.symm))
    exact z.property eq
  have Hfrom (y : R) : E.symm y.val∈V := by
    change (E.symm y.val).val≠p
    intro e
    have eq : E.symm y.val=p₀ := Subtype.ext e
    exact y.property ((E.apply_symm_apply y.val).symm.trans ((congrArg E eq).trans Ec))
  let H : V ≃ₜ R := {
    toFun := fun z=>⟨E z.val,Hto z⟩
    invFun := fun y=>⟨E.symm y.val,Hfrom y⟩
    left_inv := fun z=>Subtype.ext (E.symm_apply_apply z.val)
    right_inv := fun y=>Subtype.ext (E.apply_symm_apply y.val)
    continuous_toFun := (E.continuous.comp continuous_subtype_val).subtype_mk Hto
    continuous_invFun := (E.symm.continuous.comp continuous_subtype_val).subtype_mk Hfrom }
  letI : SimplyConnectedSpace (puncturedRoom q r) :=
    (actual_native_punctured_three_ball_is_locally_path_and_simply_connected q r hr).2
  letI : SimplyConnectedSpace V :=
    (H.trans (originalChartBallPunctureAsRealSubspace q r hr)).toHomotopyEquiv.simplyConnectedSpace
  letI : ContractibleSpace (Metric.ball q r) := (convex_ball q r).contractibleSpace ⟨q,Metric.mem_ball_self hr⟩
  letI : ContractibleSpace W := E.contractibleSpace
  obtain ⟨b,⟨hom⟩⟩:=id_nullhomotopic W
  exact a_true_open_local_room_already_pays_the_original_pair_if_its_closed_excision_is_in_the_relative_interior
    B Z Zo included b hom

theorem an_actual_half_space_chart_at_a_strict_interior_point_owns_an_entire_true_open_cartesian_ball_room
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace 3)) (p : X) (hp : p∈e.source)
    (inside : 0<(e p).val 0) :
    ∃ (U : Set X) (Uo : IsOpen U) (hU : p∈U) (r : ℝ) (hr : 0<r)
      (χ : U ≃ₜ Metric.ball (e p).val r),
      χ ⟨p,hU⟩=⟨(e p).val,Metric.mem_ball_self hr⟩ := by
  obtain ⟨T,To,Te⟩:=isOpen_induced_iff.mp e.open_target
  let q : SpaceModel := (e p).val
  let S : Set SpaceModel := T∩{v | 0<v 0}
  have roomO : IsOpen S := To.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) 0))
  have qp : q∈S := ⟨by
    change e p∈Subtype.val ⁻¹' T
    rw [Te]
    exact e.map_source hp,inside⟩
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp (roomO.mem_nhds qp)
  let U := e.source∩(fun x=>(e x).val) ⁻¹' (Metric.ball q r)
  have Uo : IsOpen U := (continuous_subtype_val.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hU : p∈U := ⟨hp,Metric.mem_ball_self hr⟩
  let f (y : Metric.ball q r) : EuclideanHalfSpace 3 := ⟨y.val,le_of_lt (sub y.property).2⟩
  have place (y : Metric.ball q r) : f y∈e.target := by
    rw [←Te]
    exact (sub y.property).1
  have ec : Continuous (fun x : U=>e x.val) :=
    continuousOn_iff_continuous_restrict.mp (e.continuousOn.mono fun _ h=>h.1)
  have fc : Continuous f := continuous_subtype_val.subtype_mk _
  have sc : Continuous (fun y : Metric.ball q r=>e.symm (f y)) := by
    apply continuousOn_univ.mp
    exact e.symm.continuousOn.comp fc.continuousOn (fun y _=>place y)
  let g : U ≃ₜ Metric.ball q r := {
    toFun := fun x=>⟨(e x.val).val,x.property.2⟩
    invFun := fun y=>⟨e.symm (f y),e.map_target (place y),by
      change (e (e.symm (f y))).val∈Metric.ball q r
      rw [e.right_inv (place y)]
      exact y.property⟩
    left_inv := fun x=>Subtype.ext (e.left_inv x.property.1)
    right_inv := by
      intro y
      apply Subtype.ext
      change (e (e.symm (f y))).val=y.val
      exact congrArg (fun x : EuclideanHalfSpace 3=>x.val) (e.right_inv (place y))
    continuous_toFun := (continuous_subtype_val.comp ec).subtype_mk _
    continuous_invFun := sc.subtype_mk _ }
  exact ⟨U,Uo,hU,r,hr,g,rfl⟩

theorem the_same_original_truncation_has_zero_local_mod_two_second_singular_homology_at_every_actual_interior_point
    {Y : Type u} {I : Type v} [TopologicalSpace Y] [T2Space X] [CompactSpace Y]
    [ChartedSpace SpaceModel X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (C : I→ActualTopologicalProductCollar X Y)
    (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    ∀ p : actualCollarTruncationCore C b J,p∉nativeActualCoreBoundary C b J →
      IsZero (originalRelativeSingularH2 ({p}ᶜ : Set (actualCollarTruncationCore C b J))) := by
  intro p inside
  let K := actualCollarTruncationCore C b J
  letI := actualNativeCoreHalfChartedSpace C b hb sep J
  let e : OpenPartialHomeomorph K (EuclideanHalfSpace 3) := chartAt (EuclideanHalfSpace 3) p
  have src : p∈e.source := mem_chart_source (EuclideanHalfSpace 3) p
  have pos : 0<(e p).val 0 := by
    by_contra hn
    have z : (e p).val 0=0 := le_antisymm (le_of_not_gt hn) (e p).property
    apply inside
    rw [←the_genuine_original_compact_pair_is_one_halfspace_manifold_whose_model_boundary_is_its_actual_cut_spheres C b hb sep J]
    change (𝓡∂ 3).IsBoundaryPoint p
    rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0=(e p).val 0
    exact z.symm
  obtain ⟨U,Uo,hU,r,hr,χ,hχ⟩:=an_actual_half_space_chart_at_a_strict_interior_point_owns_an_entire_true_open_cartesian_ball_room e p src pos
  exact the_actual_local_cartesian_room_computes_the_original_relative_second_group_at_its_same_physical_point
    U Uo p hU (e p).val r hr χ hχ

#print axioms the_actual_local_cartesian_room_computes_the_original_relative_second_group_at_its_same_physical_point
#print axioms the_same_original_truncation_has_zero_local_mod_two_second_singular_homology_at_every_actual_interior_point
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
