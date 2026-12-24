import C30RSeatSpin.OriginalPhysicalTopOrientationTransportsThroughItsActualChartAndExcision
import C30RSeatSpin.OriginalPhysicalAllCompactSupportsOnTheActualOrbitAtlasHaveTheirHigherRelativeVanishing
import C30RSeatSpin.OriginalPhysicalConvexCartesianPatchHasOneTopOrientationAtEveryActualPoint

/-! The true mod-two fundamental class on each genuine compact support
of the original three-dimensional charted carrier. Its same physical
singular chain is nonbounding at every point of that support. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Convexity Tod4 Topology
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

theorem one_actual_open_cartesian_chart_at_a_true_center_owns_its_own_real_ball_room
    (e : OpenPartialHomeomorph X SpaceModel) (p : X) (hp : p∈e.source) :
    ∃ (U : Set X) (_ : IsOpen U) (hU : p∈U) (r : ℝ) (hr : 0<r)
      (χ : U ≃ₜ Metric.ball (e p) r), χ ⟨p,hU⟩=⟨e p,Metric.mem_ball_self hr⟩ := by
  let q := e p
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hp))
  let U := e.source∩e ⁻¹' Metric.ball q r
  have Uo : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have pU : p∈U := ⟨hp,Metric.mem_ball_self rp⟩
  have jC : Continuous (fun y : Metric.ball q r=>e.symm y.val) := by
    apply continuousOn_univ.mp
    exact e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun y _=>inside y.property)
  let j (y : Metric.ball q r) : U :=
    ⟨e.symm y.val,e.map_target (inside y.property),by
       change e (e.symm y.val)∈Metric.ball q r
       rw [e.right_inv (inside y.property)]
       exact y.property⟩
  let i (x : U) : Metric.ball q r := ⟨e x.val,x.property.2⟩
  have iC : Continuous i := (continuousOn_iff_continuous_restrict.mp
    (e.continuousOn.mono (fun _ h=>h.1))).subtype_mk (fun x : U=>x.property.2)
  let E : U ≃ₜ Metric.ball q r := {
    toFun:=i
    invFun:=j
    left_inv:=fun x=>Subtype.ext (e.left_inv x.property.1)
    right_inv:=fun y=>Subtype.ext (e.right_inv (inside y.property))
    continuous_toFun:=iC
    continuous_invFun:=jC.subtype_mk (fun y=>(j y).property) }
  exact ⟨U,Uo,pU,r,rp,E,rfl⟩

theorem every_true_cartesian_room_contains_one_original_compact_neighborhood_with_a_single_relative_top_orientation
    [T2Space X] (U : Set X) (Uo : IsOpen U) (p : X) (hp : p∈U)
    (q : SpaceModel) (r : ℝ) (rp : 0<r) (χ : U ≃ₜ Metric.ball q r)
    (center : χ ⟨p,hp⟩=⟨q,Metric.mem_ball_self rp⟩) :
    ∃ K : Set X,IsCompact K ∧ p∈interior K ∧ ∃ z : NativeChain X 3,OriginalPhysicalTopOrientationOn K z := by
  let V := Metric.ball q r
  let P := Metric.closedBall q (r/2)
  let Z := Uᶜ
  let Z' := Vᶜ
  let W := Zᶜ
  let W' := Z'ᶜ
  let E : W ≃ₜ W' := (Homeomorph.setCongr (compl_compl U)).trans
    (χ.trans (Homeomorph.setCongr (compl_compl V).symm))
  have sub : P⊆V := closedBall_subset_ball (half_lt_self rp)
  let P' : Set W' := Subtype.val ⁻¹' P
  let B : Set W := E ⁻¹' P'
  let K : Set X := Subtype.val '' B
  have qP : q∈P := mem_closedBall_self (div_nonneg rp.le (by norm_num))
  have qB (y : P) : y.val∈W' := by
    change y.val∈Vᶜᶜ
    rw [compl_compl]
    exact sub y.property
  let f (y : P) : X := (E.symm ⟨y.val,qB y⟩).val
  have fc : Continuous f := continuous_subtype_val.comp
    (E.symm.continuous.comp (continuous_subtype_val.subtype_mk qB))
  have pc : IsCompact P := isCompact_closedBall _ _
  letI : CompactSpace P := isCompact_iff_compactSpace.mp pc
  have rK : range f=K := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨E.symm ⟨w.val,qB w⟩,?_,rfl⟩
      change (E (E.symm ⟨w.val,qB w⟩)).val∈P
      rw [E.apply_symm_apply]
      exact w.property
    · rintro ⟨w,hw,rfl⟩
      have h : (E w).val∈P := hw
      let y : P := ⟨(E w).val,h⟩
      refine ⟨y,?_⟩
      change (E.symm (E w)).val=w.val
      rw [E.symm_apply_apply]
  have kc : IsCompact K := rK ▸ isCompact_range fc
  have kp : K⊆W := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let T : Set W := E ⁻¹' (Subtype.val ⁻¹' Metric.ball q (r/2))
  have To : IsOpen T := (Metric.isOpen_ball.preimage continuous_subtype_val).preimage E.continuous
  have wo : IsOpen W := by change IsOpen Uᶜᶜ; rw [compl_compl]; exact Uo
  let p₀ : W := ⟨p,by change p∈Uᶜᶜ; rw [compl_compl]; exact hp⟩
  have pT : p₀∈T := by
    have Eq : (E p₀).val=q := congrArg Subtype.val center
    change (E p₀).val∈Metric.ball q (r/2)
    rw [Eq]
    exact Metric.mem_ball_self (half_pos rp)
  have topen : IsOpen ((Subtype.val : W→X) '' T) := wo.isOpenMap_subtype_val _ To
  have ti : (Subtype.val : W→X) '' T ⊆ K := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨y,ball_subset_closedBall hy,rfl⟩
  have kint : p∈interior K := interior_maximal ti topen ⟨p₀,pT,rfl⟩
  have surround : ∀ x∈P,P⊆Metric.ball x (2*r) := by
    intro x hx y hy
    rw [Metric.mem_closedBall] at hx hy
    have hx' : dist q x≤r/2 := by simpa only [dist_comm q x] using hx
    have H := (dist_triangle y q x).trans (add_le_add hy hx')
    exact lt_of_le_of_lt H (by linarith)
  obtain ⟨z,zo⟩:=one_actual_bounded_convex_cartesian_support_has_a_genuine_relative_top_orientation_nonbounding_at_every_point_of_that_same_support
    P (convex_closedBall _ _) q qP (2*r) (by positivity) surround
  obtain ⟨v,hv⟩:=(the_same_original_top_orientation_on_a_closed_support_can_be_read_in_its_actual_supplied_open_room_and_back
    P pc.isClosed Z' Metric.isOpen_ball.isClosed_compl (by change P⊆Vᶜᶜ; rw [compl_compl]; exact sub)).1 ⟨z,zo⟩
  let G : C(W',W) := ⟨E.symm,E.symm.continuous⟩
  have fwd : MapsTo E.symm P' B := by
    intro x hx
    change (E (E.symm x)).val∈P
    rw [E.apply_symm_apply]
    exact hx
  have backward : MapsTo E B P' := fun _ h=>h
  have patch : OriginalPhysicalTopOrientationOn B (nativeChainPush G 3 v) :=
    an_actual_homeomorphism_carries_the_same_top_orientation_at_all_points_of_its_true_support E.symm P' B fwd backward v hv
  have mark : (Subtype.val ⁻¹' K : Set W)=B := by
    ext x
    constructor
    · rintro ⟨u,hu,e⟩
      exact (Subtype.ext e : u=x) ▸ hu
    · intro h
      exact ⟨x,h,rfl⟩
  have zc : IsClosed Z := Uo.isClosed_compl
  refine ⟨K,kc,kint,(the_same_original_top_orientation_on_a_closed_support_can_be_read_in_its_actual_supplied_open_room_and_back K kc.isClosed Z zc kp).2 ?_⟩
  rw [mark]
  exact ⟨_,patch⟩

theorem one_genuine_global_relative_fundamental_cycle_exists_on_every_true_compact_support_of_the_original_three_dimensional_orbit_carrier
    [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X]
    (A : Set X) (ac : IsCompact A) : ∃ z : NativeChain X 3,OriginalPhysicalTopOrientationOn A z := by
  classical
  have h4 (D : Set X) (dc : IsCompact D) : OriginalActualRelativeDegreeAllBound Dᶜ 3 :=
    all_true_compact_supports_in_the_original_euclidean_charted_carrier_have_genuine_higher_relative_vanishing D dc 0
  have atPatch (p : X) : ∃ K : Set X,IsCompact K ∧ p∈interior K ∧ ∃ z,OriginalPhysicalTopOrientationOn K z := by
    let e := chartAt SpaceModel p
    obtain ⟨U,Uo,hU,r,rp,χ,hχ⟩:=one_actual_open_cartesian_chart_at_a_true_center_owns_its_own_real_ball_room e p (mem_chart_source SpaceModel p)
    exact every_true_cartesian_room_contains_one_original_compact_neighborhood_with_a_single_relative_top_orientation U Uo p hU (e p) r rp χ hχ
  have localRanks (p : X) : Nonempty (OriginalRelativeThirdGenerator ({p}ᶜ : Set X)) := by
    let e := chartAt SpaceModel p
    obtain ⟨U,Uo,hU,r,rp,χ,hχ⟩:=one_actual_open_cartesian_chart_at_a_true_center_owns_its_own_real_ball_room e p (mem_chart_source SpaceModel p)
    exact the_actual_local_cartesian_room_gives_the_same_original_puncture_its_genuine_relative_orientation_generator U Uo p hU (e p) r rp χ hχ
  choose K hK using fun p : A=>atPatch p.val
  let C (p : A) := K p∩A
  have cc (p : A) : IsCompact (C p) := (hK p).1.inter_right ac.isClosed
  have cover : A⊆⋃ p : A,interior (K p) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(hK ⟨x,hx⟩).2.1⟩
  obtain ⟨F,hF⟩:=ac.elim_finite_subcover (fun p : A=>interior (K p)) (fun _=>isOpen_interior) cover
  have eq : F.sup C=A := by
    apply le_antisymm
    · exact Finset.sup_le (fun _ _=>Set.inter_subset_right)
    · intro x hx
      obtain ⟨p,h⟩:=mem_iUnion.mp (hF hx)
      obtain ⟨k,kp⟩:=mem_iUnion.mp h
      exact (show C p⊆F.sup C from Finset.le_sup k) ⟨interior_subset kp,hx⟩
  have patch (p : A) (_ : p∈F) : ∃ z,OriginalPhysicalTopOrientationOn (C p) z := by
    obtain ⟨z,hz⟩:=(hK p).2.2
    refine ⟨z,original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace
      (compl_subset_compl.mpr Set.inter_subset_left) 2 z hz.1,fun x h=>hz.2 x h.1⟩
  have output := one_true_finite_cover_by_same_physically_oriented_compact_supports_pays_one_global_original_orientation_class F C cc h4 (fun p _=>localRanks p) patch
  rwa [eq] at output

#print axioms every_true_cartesian_room_contains_one_original_compact_neighborhood_with_a_single_relative_top_orientation
#print axioms one_genuine_global_relative_fundamental_cycle_exists_on_every_true_compact_support_of_the_original_three_dimensional_orbit_carrier
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
