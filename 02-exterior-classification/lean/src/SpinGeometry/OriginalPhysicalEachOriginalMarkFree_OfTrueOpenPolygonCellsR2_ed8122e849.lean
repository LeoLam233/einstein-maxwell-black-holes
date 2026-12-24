import C30RSeatSpin.OriginalPhysicalTheRealFrontierGraphsKeepTheirExactOrderingThroughEveryGenuineMarkFreeSlabR3
import C30RSeatSpin.OriginalPhysicalTheOpenTrueVerticalBandHasItsWholeActualPolygonClosureAndStaysInItsSameFaceR2

/-! The exact same physical face in a slab between two consecutive native
horizontal marks is a finite disjoint union of its true open vertical
bands. Their closures are explicitly the corresponding compact convex
polygons, with the same horizontal coordinate even at either pinch.
This statement uses the true original frontier and does not assume that
the whole angular face is a disk. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

private theorem actual_lower_height_order_propagates_on_the_same_real_interval
    {a b : ℝ} {f g : C(Icc a b,ℝ)}
    (comparison : (∀t : Icc a b,t.val∈Ioo a b→f t<g t) ∨
      (∀t : Icc a b,t.val∈Ioo a b→f t=g t) ∨
      (∀t : Icc a b,t.val∈Ioo a b→g t<f t))
    {t : Icc a b} (ht : t.val∈Ioo a b) (pos : f t≤g t) :
    ∀x : Icc a b,x.val∈Ioo a b→f x≤g x := by
  rcases comparison with inside|(equal|opposite)
  · exact fun x hx=>(inside x hx).le
  · exact fun x hx=>(equal x hx).le
  · exact (not_lt_of_ge pos (opposite t ht)).elim

private theorem actual_strict_open_height_gap_gives_closed_endpoint_order
    (a b : ℝ) (ab : a<b) (lo hi : C(Icc a b,ℝ))
    (gap : ∀t : Icc a b,t.val∈Ioo a b→lo t<hi t) :
    ∀t,lo t≤hi t := by
  let k (u : ℝ) : Icc a b := ⟨max a (min b u),le_max_left _ _,max_le ab.le (min_le_left _ _)⟩
  have kc : Continuous k :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have own (t : Icc a b) : k t.val=t := by
    apply Subtype.ext
    change max a (min b t.val)=t.val
    rw [min_eq_right t.property.2,max_eq_right t.property.1]
  have closed : IsClosed {t | lo (k t)≤hi (k t)} :=
    isClosed_le (lo.continuous.comp kc) (hi.continuous.comp kc)
  have inside : Ioo a b⊆{t | lo (k t)≤hi (k t)} := by
    intro t ht
    have name : k t=(⟨t,Ioo_subset_Icc_self ht⟩ : Icc a b) := own ⟨t,Ioo_subset_Icc_self ht⟩
    change lo (k t)≤hi (k t)
    rw [name]
    exact (gap _ ht).le
  intro t
  have atEnd : t.val∈closure (Ioo a b) := by rw [closure_Ioo ab.ne]; exact t.property
  have out := closure_minimal inside closed atEnd
  change lo (k t.val)≤hi (k t.val) at out
  rwa [own t] at out

structure ActualMarkedSlabBandPrice (V U : Set E) where
  openBand : IsOpen U
  inhabitedBand : U.Nonempty
  connectedBand : IsPreconnected U
  insideOriginalFace : U⊆V
  polygonModel : ∃ a b : ℝ,∃ L R : Bool,
    let K := originalActualConvexVerticalPolygon a b L R
    IsCompact K ∧ Convex ℝ K ∧ ∃ e : K ≃ₜ closure U,∀z,(e z).val.1=z.val.1

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

private theorem an_actual_slab_point_gets_its_exact_original_lower_and_upper_closed_graph_band
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r) (q : X)
    (R : ActualProjectedAngularFaceRoster
      (connectedComponentIn (originalActualAngularContourComplement P D r) q))
    (a b : ℝ) (ab : a<b)
    (gap : Disjoint (Ioo a b) (R.actualVerticalMark ∪
      (fun z=>(R.read z).1) '' originalAngularRealContourCrossings P D r))
    (x : Icc a b) (ht : x.val∈Ioo a b) (y : ℝ)
    (inside : (x.val,y)∈R.read '' connectedComponentIn (originalActualAngularContourComplement P D r) q) :
    let V := R.read '' connectedComponentIn (originalActualAngularContourComplement P D r) q
    ∃ l∈R.graphs,∃ h∈R.graphs,
      ∃ (la : l.lo≤a) (lb : b≤l.hi) (ha : h.lo≤a) (hb : b≤h.hi),
        let f := l.depthInSlab a b la lb
        let g := h.depthInSlab a b ha hb
        let U := originalActualOpenVerticalBand a b f g
        (∀t : Icc a b,t.val∈Ioo a b→f t<g t) ∧ (x.val,y)∈U ∧ U⊆V := by
  intro V
  have short : Disjoint (Ioo a b) R.actualVerticalMark := Set.disjoint_left.mpr (by
    intro t hp hm
    exact Set.disjoint_left.mp gap hp (Or.inl hm))
  obtain ⟨l,lg,h,hg,la,lb,ha,hb,yl,yh,nearest⟩ :=
    R.every_actual_point_in_a_mark_free_slab_has_its_own_nearest_two_boundary_graphs a b short x ht y inside
  let f := l.depthInSlab a b la lb
  let g := h.depthInSlab a b ha hb
  let U := originalActualOpenVerticalBand a b f g
  have wide : ∀t : Icc a b,t.val∈Ioo a b→f t<g t := by
    rcases R.the_actual_frontier_graphs_of_the_same_face_are_wholly_ordered_on_each_original_mark_free_slab
      H q a b ab gap l h lg hg la lb ha hb with proper|(same|opposite)
    · exact proper
    · exact ((yl.trans yh).ne (same x ht)).elim
    · exact (lt_asymm (yl.trans yh) (opposite x ht)).elim
  have pU : (x.val,y)∈U := ⟨ht,yl,yh⟩
  have no : Disjoint U (frontier V) := by
    apply Set.disjoint_left.mpr
    intro z hz hF
    obtain ⟨ts,low,high⟩ := hz
    let t : Icc a b := ⟨z.1,Ioo_subset_Icc_self ts⟩
    have low' : f t<z.2 := low
    have high' : z.2<g t := high
    obtain ⟨k,kg,ka,kb,kz⟩ :=
      (R.the_same_true_frontier_of_each_open_slab_is_exactly_its_old_crossing_graphs a b short t ts z.2).1 hF
    let φ := k.depthInSlab a b ka kb
    rcases nearest k kg ka kb with under|above
    · have comp := R.the_actual_frontier_graphs_of_the_same_face_are_wholly_ordered_on_each_original_mark_free_slab
        H q a b ab gap k l kg lg ka kb la lb
      have le : φ t≤f t := actual_lower_height_order_propagates_on_the_same_real_interval comp ht under t ts
      exact (not_lt_of_ge (kz.trans_le le)) low'
    · have comp := R.the_actual_frontier_graphs_of_the_same_face_are_wholly_ordered_on_each_original_mark_free_slab
        H q a b ab gap h k hg kg ha hb ka kb
      have le : g t≤φ t := actual_lower_height_order_propagates_on_the_same_real_interval comp ht above t ts
      exact (not_lt_of_ge (le.trans_eq kz.symm)) high'
  have order := actual_strict_open_height_gap_gives_closed_endpoint_order a b ab f g wide
  have contained := original_vertical_band_with_no_actual_frontier_and_one_interior_point_stays_in_the_same_face
    a b ab f g order wide V R.openImage no (x.val,y) pU inside
  exact ⟨l,lg,h,hg,la,lb,ha,hb,wide,pU,contained⟩

theorem ActualProjectedAngularFaceRoster.each_actual_original_mark_free_slab_has_its_finite_disjoint_family_of_true_open_bands_with_full_polygon_closures
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r) (q : X)
    (R : ActualProjectedAngularFaceRoster
      (connectedComponentIn (originalActualAngularContourComplement P D r) q))
    (a b : ℝ) (ab : a<b)
    (gap : Disjoint (Ioo a b) (R.actualVerticalMark ∪
      (fun z=>(R.read z).1) '' originalAngularRealContourCrossings P D r)) :
    let V := R.read '' connectedComponentIn (originalActualAngularContourComplement P D r) q
    ∃ S : Set (Set E),S.Finite ∧ S.PairwiseDisjoint id ∧
      V∩(Prod.fst ⁻¹' Ioo a b)=(⋃ U∈S,U) ∧
      ∀U∈S,Nonempty (ActualMarkedSlabBandPrice V U) := by
  classical
  intro V
  let Q : Set (ActualClosedProjectedPhysicalContourArc × ActualClosedProjectedPhysicalContourArc) :=
    {p | (p.1∈R.graphs ∧ p.2∈R.graphs) ∧
      p.1.lo≤a ∧ b≤p.1.hi ∧ p.2.lo≤a ∧ b≤p.2.hi}
  have Qf : Q.Finite := (R.finiteGraphs.prod R.finiteGraphs).subset (fun _ h=>h.1)
  letI : Fintype Q := Qf.fintype
  let f (p : Q) := p.val.1.depthInSlab a b p.property.2.1 p.property.2.2.1
  let g (p : Q) := p.val.2.depthInSlab a b p.property.2.2.2.1 p.property.2.2.2.2
  let band (p : Q) := originalActualOpenVerticalBand a b (f p) (g p)
  let Pay : Set Q := {p | (∀x : Icc a b,x.val∈Ioo a b→f p x<g p x) ∧ band p⊆V}
  have Payf : Pay.Finite := Set.toFinite Pay
  letI : Fintype Pay := Payf.fintype
  let shape (p : Pay) := band p.val
  let S := range shape
  have fin : S.Finite := Set.finite_range shape
  have all : V∩(Prod.fst ⁻¹' Ioo a b)=(⋃ U∈S,U) := by
    ext z
    constructor
    · rintro ⟨hV,hAB⟩
      let x : Icc a b := ⟨z.1,Ioo_subset_Icc_self hAB⟩
      obtain ⟨l,lg,h,hg,la,lb,ha,hb,gr,here,stay⟩ :=
        an_actual_slab_point_gets_its_exact_original_lower_and_upper_closed_graph_band
          H q R a b ab gap x hAB z.2 hV
      let p : Q := ⟨(l,h),⟨lg,hg⟩,la,lb,ha,hb⟩
      let s : Pay := ⟨p,gr,stay⟩
      exact mem_iUnion.mpr ⟨shape s,mem_iUnion.mpr ⟨⟨s,rfl⟩,here⟩⟩
    · intro hz
      obtain ⟨U,hu⟩ := mem_iUnion.mp hz
      obtain ⟨⟨p,rfl⟩,hz⟩ := mem_iUnion.mp hu
      exact ⟨p.property.2 hz,(by obtain ⟨t,_,_⟩ := hz; exact t)⟩
  have boundaryLow (p : Pay) (x : Icc a b) (ht : x.val∈Ioo a b) :
      (x.val,f p.val x)∈frontier V := by
    have short : Disjoint (Ioo a b) R.actualVerticalMark := Set.disjoint_left.mpr (by
      intro t h hm; exact Set.disjoint_left.mp gap h (Or.inl hm))
    exact (R.the_same_true_frontier_of_each_open_slab_is_exactly_its_old_crossing_graphs a b short x ht _).2
      ⟨p.val.val.1,p.val.property.1.1,p.val.property.2.1,p.val.property.2.2.1,rfl⟩
  have boundaryHigh (p : Pay) (x : Icc a b) (ht : x.val∈Ioo a b) :
      (x.val,g p.val x)∈frontier V := by
    have short : Disjoint (Ioo a b) R.actualVerticalMark := Set.disjoint_left.mpr (by
      intro t h hm; exact Set.disjoint_left.mp gap h (Or.inl hm))
    exact (R.the_same_true_frontier_of_each_open_slab_is_exactly_its_old_crossing_graphs a b short x ht _).2
      ⟨p.val.val.2,p.val.property.1.2,p.val.property.2.2.2.1,p.val.property.2.2.2.2,rfl⟩
  have nb (p : Pay) (z : E) (hz : z∈shape p) : z∉frontier V :=
    fun h=>h.2 (R.openImage.interior_eq.symm ▸ p.property.2 hz)
  have agree (p p' : Pay) (z : E) (hz : z∈shape p) (hz' : z∈shape p') : shape p=shape p' := by
    obtain ⟨t,lo,hi⟩ := hz
    obtain ⟨_,lo',hi'⟩ := hz'
    let x : Icc a b := ⟨z.1,Ioo_subset_Icc_self t⟩
    have low : f p.val x=f p'.val x := by
      rcases lt_trichotomy (f p.val x) (f p'.val x) with higher|same|lower
      · exact (nb p (x.val,f p'.val x) ⟨t,higher,lo'.trans hi⟩ (boundaryLow p' x t)).elim
      · exact same
      · exact (nb p' (x.val,f p.val x) ⟨t,lower,lo.trans hi'⟩ (boundaryLow p x t)).elim
    have high : g p.val x=g p'.val x := by
      rcases lt_trichotomy (g p.val x) (g p'.val x) with lower|same|higher
      · exact (nb p' (x.val,g p.val x) ⟨t,lo'.trans hi,lower⟩ (boundaryHigh p x t)).elim
      · exact same
      · exact (nb p (x.val,g p'.val x) ⟨t,lo.trans hi',higher⟩ (boundaryHigh p' x t)).elim
    have fSame : ∀t' : Icc a b,t'.val∈Ioo a b→f p.val t'=f p'.val t' := by
      rcases R.the_actual_frontier_graphs_of_the_same_face_are_wholly_ordered_on_each_original_mark_free_slab
        H q a b ab gap p.val.val.1 p'.val.val.1 p.val.property.1.1 p'.val.property.1.1
        p.val.property.2.1 p.val.property.2.2.1 p'.val.property.2.1 p'.val.property.2.2.1 with l|(e|r)
      · exact ((l x t).ne low).elim
      · exact e
      · exact ((r x t).ne low.symm).elim
    have gSame : ∀t' : Icc a b,t'.val∈Ioo a b→g p.val t'=g p'.val t' := by
      rcases R.the_actual_frontier_graphs_of_the_same_face_are_wholly_ordered_on_each_original_mark_free_slab
        H q a b ab gap p.val.val.2 p'.val.val.2 p.val.property.1.2 p'.val.property.1.2
        p.val.property.2.2.2.1 p.val.property.2.2.2.2 p'.val.property.2.2.2.1 p'.val.property.2.2.2.2 with l|(e|r)
      · exact ((l x t).ne high).elim
      · exact e
      · exact ((r x t).ne high.symm).elim
    ext w
    constructor
    · rintro ⟨t',lo',hi'⟩
      have ff := fSame ⟨w.1,Ioo_subset_Icc_self t'⟩ t'
      have gg := gSame ⟨w.1,Ioo_subset_Icc_self t'⟩ t'
      exact ⟨t',ff ▸ lo',gg ▸ hi'⟩
    · rintro ⟨t',lo',hi'⟩
      have ff := fSame ⟨w.1,Ioo_subset_Icc_self t'⟩ t'
      have gg := gSame ⟨w.1,Ioo_subset_Icc_self t'⟩ t'
      exact ⟨t',ff.symm ▸ lo',gg.symm ▸ hi'⟩
  have dis : S.PairwiseDisjoint id := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ different
    exact Set.disjoint_left.mpr (fun ⦃z⦄ hp hq=>different (agree p q z hp hq))
  refine ⟨S,fin,dis,all,?_⟩
  rintro _ ⟨p,rfl⟩
  have order := actual_strict_open_height_gap_gives_closed_endpoint_order a b ab (f p.val) (g p.val) p.property.1
  obtain ⟨op,connected,existsP,l,h,Kc,Kconv,straight,reading⟩ :=
    the_same_actual_open_vertical_band_has_exact_compact_polygonal_closure a b ab (f p.val) (g p.val) order p.property.1
  exact ⟨⟨op,existsP,connected,p.property.2,a,b,l,h,Kc,Kconv,straight,reading⟩⟩

#print axioms ActualProjectedAngularFaceRoster.each_actual_original_mark_free_slab_has_its_finite_disjoint_family_of_true_open_bands_with_full_polygon_closures
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

