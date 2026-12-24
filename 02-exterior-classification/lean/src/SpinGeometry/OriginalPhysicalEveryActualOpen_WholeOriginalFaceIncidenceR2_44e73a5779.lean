import Mathlib.Topology.Connected.Clopen
import C30RSeatSpin.OriginalPhysicalTheActualNativeAngularContourNetworkHasOnlyFinitelyManyPlanarComplementaryFacesR4

/-! The same genuine planar complementary faces are incident to entire
open contour edges, rather than to arbitrary pieces of an edge. On one
physical signed room a face meeting the center has one actual half-ball on
its own side. The entire zero axis in that room belongs to its closure.
The incidence is therefore open and closed in the real parameter interval.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

variable {X : Type*} [TopologicalSpace X]

private theorem the_same_connected_face_occupies_one_complete_original_angular_half_room
    (U : Set X) (x p : X) (e : OpenPartialHomeomorph X E) (ep : p∈e.source)
    (actual : ∀ q∈e.source,q∈U↔(e q).1≠0)
    (hp : p∈closure (connectedComponentIn U x)) :
    ∃ O : Set X,IsOpen O ∧ p∈O ∧ O⊆e.source ∧
      ∀ q∈O,(e q).1=0→q∈closure (connectedComponentIn U x) := by
  obtain ⟨δ,positive,inside⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source ep)
  let B := Metric.ball (e p) δ
  let O := e.source ∩ e ⁻¹' B
  have Oo : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have Op : p∈O := ⟨ep,Metric.mem_ball_self positive⟩
  obtain ⟨w,hw,wF⟩ := (_root_.mem_closure_iff.mp hp) O Oo Op
  have wU : w∈U := connectedComponentIn_subset U x wF
  have nw : (e w).1≠0 := (actual w hw.1).1 wU
  obtain ⟨sgn,good⟩ : ∃ s : ℝ,0<s*(e w).1 := by
    rcases lt_or_gt_of_ne nw with negative|pos
    · exact ⟨-1,by simpa only [neg_mul,one_mul] using neg_pos.mpr negative⟩
    · exact ⟨1,by simpa only [one_mul] using pos⟩
  let H := {v : E | 0<sgn*v.1}
  let S := B∩H
  have hc : Convex ℝ H := by
    intro u hu v hv a b ha hb sum
    change 0<sgn*(a*u.1+b*v.1)
    change 0<sgn*u.1 at hu
    change 0<sgn*v.1 at hv
    rw [mul_add,mul_left_comm sgn a,mul_left_comm sgn b]
    obtain pa|pb : 0<a ∨ 0<b := by by_contra! h; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos pa hu) (mul_nonneg hb hv.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu.le) (mul_pos pb hv)
  have Sc : Convex ℝ S := (convex_ball _ _).inter hc
  have target : S⊆e.target := fun _ hz=>inside hz.1
  have owned : e.symm '' S⊆U := by
    rintro _ ⟨z,hz,rfl⟩
    apply (actual _ (e.map_target (target hz))).2
    rw [e.right_inv (target hz)]
    intro eq
    have pos : 0<sgn*z.1 := hz.2
    rw [eq,mul_zero] at pos
    exact (lt_irrefl 0) pos
  have pre : IsPreconnected (e.symm '' S) :=
    Sc.isPreconnected.image _ (e.continuousOn_symm.mono target)
  have wS : e w∈S := ⟨hw.2,good⟩
  have all : e.symm '' S⊆connectedComponentIn U x := by
    have h := pre.subset_connectedComponentIn ⟨e w,wS,e.left_inv hw.1⟩ owned
    rwa [←connectedComponentIn_eq wF] at h
  refine ⟨O,Oo,Op,inter_subset_left,?_⟩
  intro q hq zero
  let seg (t : ℝ) := (1-t) • e q + t • e w
  have c : Continuous seg := by dsimp [seg]; fun_prop
  have atZero : seg 0=e q := by simp [seg]
  have lower : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  have upper : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t<1 :=
    (show ∀ᶠ t : ℝ in 𝓝 (0:ℝ),t<1 from Iio_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have run : ∀ᶠ t in 𝓝[>] (0:ℝ),seg t∈S := by
    filter_upwards [lower,upper] with t lb ub
    refine ⟨(convex_ball (e p) δ) hq.2 hw.2 (sub_nonneg.mpr ub.le) lb.le (by ring),?_⟩
    change 0<sgn*((1-t)*(e q).1+t*(e w).1)
    rw [zero,mul_zero,zero_add,mul_left_comm sgn t]
    exact mul_pos lb good
  have tends : Tendsto seg (𝓝[>] (0:ℝ)) (𝓝 (e q)) := by
    rw [←atZero]
    exact c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have stay : Tendsto seg (𝓝[>] (0:ℝ)) (𝓝[e.target] (e q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tends,run.mono fun _ h=>target h⟩
  have back : Tendsto e.symm (𝓝[e.target] (e q)) (𝓝 q) := by
    have f := e.continuousOn_symm (e q) (e.map_source hq.1)
    change Tendsto e.symm (𝓝[e.target] (e q)) (𝓝 (e.symm (e q))) at f
    rwa [e.left_inv hq.1] at f
  exact mem_closure_of_tendsto (back.comp stay) (run.mono fun t ht=>all ⟨seg t,ht,rfl⟩)

theorem any_open_edge_of_the_actual_contour_arrangement_is_either_entirely_incident_to_each_original_face_or_disjoint_from_its_closure
    [T2Space X] {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (i : ↥P) (bounds : ∀ j : ↥P,0<r j.val ∧ r j.val≤(D j.val).limit)
    (a b : ℝ) (inside : ∀t∈Ioo a b,(D i.val).realCircle (r i.val) t∈(D i.val).actualContour (r i.val))
    (noOther : ∀t∈Ioo a b,∀ j : ↥P,j≠i→(D i.val).realCircle (r i.val) t∉(D j.val).actualContour (r j.val))
    (x : X) :
    let U := originalActualAngularContourComplement P D r
    let Γ := (D i.val).realCircle (r i.val) '' Ioo a b
    let F := connectedComponentIn U x
    Γ⊆closure F ∨ Disjoint Γ (closure F) := by
  classical
  intro U Γ F
  let C (j : ↥P) := (D j.val).actualContour (r j.val)
  let γ := (D i.val).realCircle (r i.val)
  let J := Ioo a b
  let g : J→X := fun t=>γ t.val
  have cg : Continuous g :=
    ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact
      (bounds i).1.le (bounds i).2).1.comp continuous_subtype_val
  let V : Set J := g ⁻¹' closure F
  have closedV : IsClosed V := isClosed_closure.preimage cg
  have openV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    let p := g t
    have pF : p∈closure F := ht
    have pCi : p∈C i := inside _ t.property
    let W := (⋃ j : ↥P, if j=i then (∅ : Set X) else C j)ᶜ
    have Wo : IsOpen W := (isClosed_iUnion_of_finite (fun (j : ↥P)=>by
      by_cases same : j=i
      · simp [same]
      · simpa [same] using ((D j.val).true_real_circle_is_continuous_and_its_actual_set_is_compact
          (bounds j).1.le (bounds j).2).2.isClosed)).isOpen_compl
    have pW : p∈W := by
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases same : j=i
      · simpa [same] using hj
      · exact noOther _ t.property j same (by simpa [same] using hj)
    obtain ⟨e,pe,_,_,read⟩ :=
      one_actual_angular_circle_has_a_signed_squared_radius_coordinate_in_its_own_native_open_room
        (D i.val) (bounds i).1 (bounds i).2 p pCi
    let f := (D i.val).chart.trans e
    let A := f.restr W
    have own : p∈(D i.val).chart.source :=
      ((D i.val).the_actual_native_contour_is_exactly_the_original_chart_radial_level
        (bounds i).1 (bounds i).2).le pCi |>.1
    have aS : A.source=f.source∩W := f.restr_source' _ Wo
    have pA : p∈A.source := aS.symm ▸ ⟨⟨own,pe⟩,pW⟩
    have zeroAxis (q : X) (hq : q∈A.source) : (A q).1=0↔q∈C i := by
      have qs : q∈(D i.val).chart.source := (aS ▸ hq).1.1
      change (e ((D i.val).chart q)).1=0↔q∈(D i.val).actualContour (r i.val)
      rw [read,sub_eq_zero]
      rw [(D i.val).the_actual_native_contour_is_exactly_the_original_chart_radial_level (bounds i).1 (bounds i).2]
      exact ⟨fun h=>⟨qs,h⟩,fun h=>h.2⟩
    have sign (q : X) (hq : q∈A.source) : q∈U↔(A q).1≠0 := by
      rw [ne_eq,zeroAxis q hq]
      constructor
      · intro m h
        exact m (mem_iUnion.mpr ⟨i,h⟩)
      · intro m h
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        by_cases same : j=i
        · exact m (same ▸ hj)
        · exact (aS ▸ hq).2 (mem_iUnion.mpr ⟨j,by simpa [same] using hj⟩)
    obtain ⟨B,Bo,pB,under,puts⟩ :=
      the_same_connected_face_occupies_one_complete_original_angular_half_room U x p A pA sign pF
    have around : ∀ᶠ u in 𝓝 t,g u∈B := cg.continuousAt (Bo.mem_nhds pB)
    exact around.mono (fun u hu=>puts _ hu ((zeroAxis _ (under hu)).2 (inside _ u.property)))
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have clopen : IsClopen V := ⟨closedV,openV⟩
  rcases isClopen_iff.mp clopen with emptyV|allV
  · right
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ctr
    have m : (⟨t,ht⟩ : J)∈V := ctr
    rw [emptyV] at m
    exact False.elim m
  · left
    rintro _ ⟨t,ht,rfl⟩
    have m : (⟨t,ht⟩ : J)∈V := allV.symm ▸ mem_univ _
    exact m

#print axioms any_open_edge_of_the_actual_contour_arrangement_is_either_entirely_incident_to_each_original_face_or_disjoint_from_its_closure
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

