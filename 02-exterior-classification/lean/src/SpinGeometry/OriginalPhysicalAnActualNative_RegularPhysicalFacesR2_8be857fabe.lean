import C30RSeatSpin.OriginalPhysicalTheSameCompactAngularSurfaceHasOneEmbeddedGraphAndAllOfItsExactRegularPolygonAttachments

/-! At any genuine straight-axis room of the same angular skeleton
both half-rooms belong to actual complementary faces. Regular openness
rules out the same face on both sides. These are all incident faces,
including on a cut introduced within one original angular chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem ActualOriginalAngularRegularPolygonCensus.an_actual_straight_axis_room_reads_exactly_two_different_incident_faces_of_the_native_angular_skeleton
    {C : Set X} (Q : ActualOriginalAngularRegularPolygonCensus C)
    (e : OpenPartialHomeomorph X E) (p : X) (room : p∈e.source) (zero : (e p).1=0)
    (sameAxis : ∀ q∈e.source,
      q∈(C∪⋃ O∈Q.original.cuts,closure O) ↔ (e q).1=0) :
    ∃ U V : Set X,U∈Q.original.polygons ∧ V∈Q.original.polygons ∧ U≠V ∧
      ∀ W∈Q.original.polygons,p∈frontier W↔W=U ∨ W=V := by
  classical
  let S := C∪⋃ O∈Q.original.cuts,closure O
  have pS : p∈S := (sameAxis p room).2 zero
  obtain ⟨δ,pos,contain⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source room)
  let Ball := Metric.ball (e p) δ
  let O := e.source∩e ⁻¹' Ball
  have Oo : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have po : p∈O := ⟨room,Metric.mem_ball_self pos⟩
  let H (s : ℝ) := {z : E | 0<s*z.1}
  let patch (s : ℝ) := e.symm '' (Ball∩H s)
  have cv (s : ℝ) : Convex ℝ (H s) := by
    intro x hx y hy a b ha hb sum
    change 0<s*(a*x.1+b*y.1)
    change 0<s*x.1 at hx
    change 0<s*y.1 at hy
    rw [mul_add,mul_left_comm s a,mul_left_comm s b]
    have posi : 0<a ∨ 0<b := by by_contra! h; linarith
    exact posi.elim (fun a0=>add_pos_of_pos_of_nonneg (mul_pos a0 hx) (mul_nonneg hb hy.le))
      (fun b0=>add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos b0 hy))
  have patchPre (s : ℝ) : IsPreconnected (patch s) :=
    ((convex_ball _ _).inter (cv s)).isPreconnected.image _ (e.continuousOn_symm.mono (fun _ hz=>contain hz.1))
  have patchIn (s : ℝ) : patch s⊆Sᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    have target := contain hx.1
    have osc : 0<s*x.1 := hx.2
    intro outside
    have qS := (sameAxis _ (e.map_target target)).1 outside
    rw [e.right_inv target] at qS
    rw [qS,mul_zero] at osc
    exact lt_irrefl _ osc
  have point (s : ℝ) (sn : s=1 ∨ s=(-1)) :
      ∃ z∈Ball,z∈H s := by
    let z : E := (s*(δ/2),(e p).2)
    have zs : dist z (e p)=δ/2 := by
      change dist (s*(δ/2),(e p).2) (e p)=δ/2
      rw [Prod.dist_eq,dist_self,Real.dist_eq,zero,sub_zero,abs_mul]
      have absS : |s|=1 := sn.elim (fun r=>by rw [r]; norm_num) (fun r=>by rw [r]; norm_num)
      rw [absS,one_mul,abs_of_pos (by linarith : 0<δ/2),max_eq_left (by linarith)]
    have inB : z∈Ball := by change dist z (e p)<δ; rw [zs]; linarith
    have same : s*(s*(δ/2))=δ/2 := sn.elim
      (fun h=>by rw [h]; ring) (fun h=>by rw [h]; ring)
    have sign : z∈H s := by
      change 0<s*(s*(δ/2))
      rw [same]
      linarith
    exact ⟨z,inB,sign⟩
  have inFace (s : ℝ) (hs : s=1 ∨ s=(-1)) :
      ∃ U∈Q.original.polygons,patch s⊆U := by
    obtain ⟨z,zB,zH⟩ := point s hs
    let x := e.symm z
    have xPatch : x∈patch s := ⟨z,⟨zB,zH⟩,rfl⟩
    have xS : x∈Sᶜ := patchIn s xPatch
    have some := (Set.ext_iff.mp Q.original.skeleton_exact x).1 xS
    obtain ⟨U,hU⟩ := mem_iUnion.mp some
    obtain ⟨u,xU⟩ := mem_iUnion.mp hU
    have component := (Q.original.every_actual_polygon_is_one_full_complement_component_and_its_entire_frontier_lies_on_the_native_graph U u).1 x xU
    exact ⟨U,u,(patchPre s).subset_connectedComponentIn xPatch (patchIn s) |>.trans component.le⟩
  obtain ⟨U,u,up⟩ := inFace 1 (Or.inl rfl)
  obtain ⟨V,v,vp⟩ := inFace (-1) (Or.inr rfl)
  have axisClosure (s : ℝ) (hs : s=1 ∨ s=(-1)) (q : X)
      (qo : q∈O) (qz : (e q).1=0) : q∈closure (patch s) := by
    obtain ⟨w,wB,wH⟩ := point s hs
    let seg (t : ℝ) := (1-t) • e q+t • w
    have segC : Continuous seg := by dsimp [seg]; fun_prop
    have start : seg 0=e q := by simp [seg]
    have r0 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
    have r1 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t<1 :=
      (show ∀ᶠ t : ℝ in 𝓝 (0:ℝ),t<1 from Iio_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    have into : ∀ᶠ t in 𝓝[>] (0:ℝ),seg t∈Ball∩H s := by
      filter_upwards [r0,r1] with t ht ht'
      refine ⟨(convex_ball (e p) δ) qo.2 wB (sub_nonneg.mpr ht'.le) ht.le (by ring),?_⟩
      change 0<s*((1-t)*(e q).1+t*w.1)
      rw [qz,mul_zero,zero_add,mul_left_comm s t]
      exact mul_pos ht wH
    have near : Tendsto seg (𝓝[>] (0:ℝ)) (𝓝 (e q)) := by
      rw [←start]
      exact segC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have stay : Tendsto seg (𝓝[>] (0:ℝ)) (𝓝[e.target] (e q)) :=
      tendsto_nhdsWithin_iff.mpr ⟨near,into.mono (fun _ hi=>contain hi.1)⟩
    have back := e.continuousOn_symm (e q) (e.map_source qo.1)
    change Tendsto e.symm (𝓝[e.target] (e q)) (𝓝 (e.symm (e q))) at back
    rw [e.left_inv qo.1] at back
    exact mem_closure_of_tendsto (back.comp stay) (into.mono (fun t h=>⟨seg t,h,rfl⟩))
  have localSide (q : X) (qo : q∈O) :
      q∈patch 1 ∨ q∈patch (-1) ∨ (e q).1=0 := by
    rcases lt_trichotomy (0:ℝ) (e q).1 with p|z|n
    · exact Or.inl ⟨e q,⟨qo.2,by change 0<(1:ℝ)*(e q).1; rwa [one_mul]⟩,e.left_inv qo.1⟩
    · exact Or.inr (Or.inr z.symm)
    · exact Or.inr (Or.inl ⟨e q,⟨qo.2,by change 0<(-1:ℝ)*(e q).1; rw [neg_mul,one_mul]; exact neg_pos.mpr n⟩,e.left_inv qo.1⟩)
  have overU : p∈closure U := closure_mono up (axisClosure 1 (Or.inl rfl) p po zero)
  have overV : p∈closure V := closure_mono vp (axisClosure (-1) (Or.inr rfl) p po zero)
  have noU : p∉U := fun h=>
    (show p∈Sᶜ from (Set.ext_iff.mp Q.original.skeleton_exact p).2
      (mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨u,h⟩⟩)) pS
  have noV : p∉V := fun h=>
    (show p∈Sᶜ from (Set.ext_iff.mp Q.original.skeleton_exact p).2
      (mem_iUnion.mpr ⟨V,mem_iUnion.mpr ⟨v,h⟩⟩)) pS
  have different : U≠V := by
    intro equal
    have covered : O⊆closure U := by
      intro q qo
      rcases localSide q qo with a|b|z
      · exact subset_closure (up a)
      · exact subset_closure (equal.symm ▸ vp b)
      · exact closure_mono up (axisClosure 1 (Or.inl rfl) q qo z)
    have pin := interior_maximal covered Oo po
    obtain ⟨R⟩ := Q.regularCell U u
    exact noU (R.regularOpen ▸ pin)
  refine ⟨U,V,u,v,different,?_⟩
  intro W w
  constructor
  · intro h
    obtain ⟨q,qo,qW⟩ := (_root_.mem_closure_iff.mp h.1) O Oo po
    have qS : q∈Sᶜ := (Set.ext_iff.mp Q.original.skeleton_exact q).2
      (mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨w,qW⟩⟩)
    rcases localSide q qo with a|b|z
    · exact Or.inl (by by_contra n; exact Set.disjoint_left.mp (Q.original.differentPolygons w u n) qW (up a))
    · exact Or.inr (by by_contra n; exact Set.disjoint_left.mp (Q.original.differentPolygons w v n) qW (vp b))
    · exact (qS ((sameAxis q qo.1).2 z)).elim
  · rintro (rfl|rfl)
    · exact ⟨overU,fun h=>noU (interior_subset h)⟩
    · exact ⟨overV,fun h=>noV (interior_subset h)⟩

#print axioms ActualOriginalAngularRegularPolygonCensus.an_actual_straight_axis_room_reads_exactly_two_different_incident_faces_of_the_native_angular_skeleton
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
