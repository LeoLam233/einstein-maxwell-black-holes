import C30RSeatSpin.OriginalPhysicalEveryActualMarkFreeVerticalFibreHasItsNearestOriginalBoundaryGraphsOnBothSidesR2
import C30RSeatSpin.OriginalPhysicalTwoGraphsOfTheSameGenuineContourThatMeetCoincideThroughoutTheOriginalSlab

/-! Between the original finite marked horizontal levels, the actual
frontier graphs do not cross. Exclude the horizontal values of true circle
crossings as well as the exact finite graph endpoints. Every graph then
lies wholly on one of the same original physical circles because the
labels are a finite disjoint closed cover of its real parameter interval.
If two heights agree once, the common original circle and the one genuine
horizontal projection force equality throughout the slab. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

variable {X : Type*} [TopologicalSpace X]

def originalAngularRealContourCrossings
    (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ) : Set X :=
  ⋃ i : ↥P,⋃ j : ↥P,
    {z | i≠j ∧ z∈(D i.val).actualContour (r i.val) ∧ z∈(D j.val).actualContour (r j.val)}

theorem the_original_angular_real_crossing_set_is_finite
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r) :
    (originalAngularRealContourCrossings P D r).Finite := by
  apply Set.finite_iUnion
  intro i
  apply Set.finite_iUnion
  intro j
  by_cases s : i=j
  · subst j
    simp
  · exact (H.2.1 i.val i.property j.val j.property (fun e=>s (Subtype.ext e))).subset
      (fun _ h=>h.2)

private def originalActualSlabClampedTime (a b : ℝ) (hab : a≤b) (t : ℝ) : Icc a b :=
  ⟨max a (min b t),le_max_left _ _,max_le hab (min_le_left _ _)⟩

private theorem original_actual_slab_time_reads_itself
    {a b : ℝ} (hab : a≤b) (t : Icc a b) : originalActualSlabClampedTime a b hab t.val=t := by
  apply Subtype.ext
  change max a (min b t.val)=t.val
  rw [min_eq_right t.property.2,max_eq_right t.property.1]

private theorem original_actual_slab_clamped_time_is_continuous (a b : ℝ) (hab : a≤b) :
    Continuous (originalActualSlabClampedTime a b hab) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem ActualProjectedAngularFaceRoster.the_actual_frontier_graphs_of_the_same_face_are_wholly_ordered_on_each_original_mark_free_slab
    [T2Space X] [ChartedSpace E X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r) (q : X)
    (R : ActualProjectedAngularFaceRoster
      (connectedComponentIn (originalActualAngularContourComplement P D r) q))
    (a b : ℝ) (ab : a<b)
    (gap : Disjoint (Ioo a b) (R.actualVerticalMark ∪
      (fun z=>(R.read z).1) '' originalAngularRealContourCrossings P D r))
    (l h : ActualClosedProjectedPhysicalContourArc) (lG : l∈R.graphs) (hG : h∈R.graphs)
    (la : l.lo≤a) (lb : b≤l.hi) (ha : h.lo≤a) (hb : b≤h.hi) :
    let f := l.depthInSlab a b la lb
    let g := h.depthInSlab a b ha hb
    (∀t : Icc a b,t.val∈Ioo a b→f t<g t) ∨
      (∀t : Icc a b,t.val∈Ioo a b→f t=g t) ∨
      (∀t : Icc a b,t.val∈Ioo a b→g t<f t) := by
  classical
  intro f g
  let I := ↥P
  let C (i : I) := (D i.val).actualContour (r i.val)
  let U := originalActualAngularContourComplement P D r
  let F := connectedComponentIn U q
  let V := R.read '' F
  have bd (i : I) : 0<r i.val ∧ r i.val≤(D i.val).limit :=
    ⟨(D i.val).inner_pos.trans (H.1 i.val i.property).1,(H.1 i.val i.property).2.le⟩
  have Cclosed (i : I) : IsClosed (C i) :=
    ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact (bd i).1.le (bd i).2).2.isClosed
  have Uo : IsOpen U := (isClosed_iUnion_of_finite Cclosed).isOpen_compl
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  letI : LocallyConnectedSpace X := inferInstance
  have Fo : IsOpen F := Uo.connectedComponentIn
  have onContour (z : X) (hz : z∈frontier F) : z∈⋃i:I,C i := by
    by_contra no
    have hzU : z∈U := no
    let M := connectedComponentIn U z
    have Mo : IsOpen M := Uo.connectedComponentIn
    have hzM : z∈M := mem_connectedComponentIn hzU
    obtain ⟨y,hyM,hyF⟩ := (_root_.mem_closure_iff.mp hz.1) M Mo hzM
    have eq : M=F := (connectedComponentIn_eq hyM).trans (connectedComponentIn_eq hyF).symm
    have own : z∈F := eq ▸ hzM
    exact hz.2 (Fo.interior_eq.symm ▸ own)
  have g₀ : Disjoint (Ioo a b) R.actualVerticalMark :=
    Set.disjoint_left.mpr (by intro t ht hp; exact Set.disjoint_left.mp gap ht (Or.inl hp))
  let clip := originalActualSlabClampedTime a b ab.le
  have clip_eq (t : Icc a b) : clip t.val=t := original_actual_slab_time_reads_itself ab.le t
  let x (k : C(Icc a b,ℝ)) (t : ℝ) : E := (t,k (clip t))
  have xc (k : C(Icc a b,ℝ)) : Continuous (x k) :=
    continuous_id.prodMk (k.continuous.comp (original_actual_slab_clamped_time_is_continuous a b ab.le))
  let phys (k : C(Icc a b,ℝ)) (t : ℝ) := R.read.symm (x k t)
  have lfront (t : ℝ) (ht : t∈Ioo a b) : x f t∈frontier V := by
    have ee := R.the_same_true_frontier_of_each_open_slab_is_exactly_its_old_crossing_graphs a b g₀
      ⟨t,ht.1.le,ht.2.le⟩ ht (f (clip t))
    have id : clip t=(⟨t,ht.1.le,ht.2.le⟩ : Icc a b) := Subtype.ext (congrArg Subtype.val
      (original_actual_slab_time_reads_itself ab.le ⟨t,ht.1.le,ht.2.le⟩))
    exact ee.mpr ⟨l,lG,la,lb,congrArg f id⟩
  have hfront (t : ℝ) (ht : t∈Ioo a b) : x g t∈frontier V := by
    have ee := R.the_same_true_frontier_of_each_open_slab_is_exactly_its_old_crossing_graphs a b g₀
      ⟨t,ht.1.le,ht.2.le⟩ ht (g (clip t))
    have id : clip t=(⟨t,ht.1.le,ht.2.le⟩ : Icc a b) := Subtype.ext (congrArg Subtype.val
      (original_actual_slab_time_reads_itself ab.le ⟨t,ht.1.le,ht.2.le⟩))
    exact ee.mpr ⟨h,hG,ha,hb,congrArg g id⟩
  have original (k : C(Icc a b,ℝ)) (kh : ∀t∈Ioo a b,x k t∈frontier V)
      (t : ℝ) (ht : t∈Ioo a b) : phys k t∈frontier F ∧ x k t∈R.read.target ∧ R.read (phys k t)=x k t := by
    have front := kh t ht
    change x k t∈frontier (R.read '' F) at front
    rw [R.frontier_exact] at front
    obtain ⟨p,hp,eq⟩ := front
    have ps : p∈R.read.source := R.sameRoom hp.1
    have back : phys k t=p := by
      change R.read.symm (x k t)=p
      rw [←eq,R.read.left_inv ps]
    exact ⟨back.symm ▸ hp,eq ▸ R.read.map_source ps,by rw [back,eq]⟩
  have physC (k : C(Icc a b,ℝ)) (kh : ∀t∈Ioo a b,x k t∈frontier V) :
      ContinuousOn (phys k) (Ioo a b) :=
    R.read.continuousOn_symm.comp (xc k).continuousOn (fun t ht=>(original k kh t ht).2.1)
  have unique (k : C(Icc a b,ℝ)) (kh : ∀t∈Ioo a b,x k t∈frontier V)
      (t : ℝ) (ht : t∈Ioo a b) {i j : I} (ci : phys k t∈C i) (cj : phys k t∈C j) : i=j := by
    by_contra ne
    have cross : phys k t∈originalAngularRealContourCrossings P D r :=
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,ne,ci,cj⟩⟩
    have rooted : (R.read (phys k t)).1=t := congrArg Prod.fst (original k kh t ht).2.2
    exact Set.disjoint_left.mp gap ht (Or.inr ⟨phys k t,cross,rooted⟩)
  have allOn (k : C(Icc a b,ℝ)) (kh : ∀t∈Ioo a b,x k t∈frontier V)
      (t₀ : ℝ) (ht₀ : t₀∈Ioo a b) (i : I) (own : phys k t₀∈C i) :
      ∀t∈Ioo a b,phys k t∈C i := by
    let J := Ioo a b
    let u (t : J) := phys k t.val
    have uc : Continuous u := continuousOn_iff_continuous_domRestrict.mp (physC k kh)
    let A := u ⁻¹' C i
    have Ac : IsClosed A := (Cclosed i).preimage uc
    have other : Aᶜ=⋃j:I,if j=i then (∅ : Set J) else u ⁻¹' C j := by
      ext t
      constructor
      · intro out
        obtain ⟨j,hj⟩ := mem_iUnion.mp (onContour _ (original k kh t.val t.property).1)
        have ne : j≠i := by
          intro eq
          have hj' : u t∈C j := hj
          have hi : u t∈C i := eq ▸ hj'
          exact out hi
        exact mem_iUnion.mpr ⟨j,by simpa [ne] using hj⟩
      · intro m belong
        obtain ⟨j,hj⟩ := mem_iUnion.mp m
        by_cases same : j=i
        · simpa [same] using hj
        · exact same (unique k kh t.val t.property (by simpa [same] using hj) belong)
    have Ao : IsOpen A := by
      apply isClosed_compl_iff.mp
      rw [other]
      apply isClosed_iUnion_of_finite
      intro j
      by_cases same : j=i
      · simp [same]
      · simpa [same] using (Cclosed j).preimage uc
    letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have all : A=univ := IsClopen.eq_univ ⟨Ac,Ao⟩ ⟨⟨t₀,ht₀⟩,own⟩
    exact fun t ht=>show (⟨t,ht⟩ : J)∈A from all.symm ▸ mem_univ _
  by_cases touch : ∃t : Icc a b,t.val∈Ioo a b ∧ f t=g t
  · right; left
    obtain ⟨t₀,hm,eq⟩ := touch
    have clip₀ : clip t₀.val=t₀ := original_actual_slab_time_reads_itself ab.le t₀
    have atX : x f t₀.val=x g t₀.val := Prod.ext rfl (by change f (clip t₀.val)=g (clip t₀.val); rwa [clip₀])
    have pp : phys f t₀.val=phys g t₀.val := congrArg R.read.symm atX
    obtain ⟨i,belongs⟩ := mem_iUnion.mp (onContour _ (original f lfront t₀.val hm).1)
    have Ftrue := allOn f lfront t₀.val hm i belongs
    have Gtrue := allOn g hfront t₀.val hm i (pp ▸ belongs)
    have together := the_same_genuine_original_contour_cannot_give_two_distinct_horizontal_graphs_on_a_slab_after_one_agreement
      (D i.val) (r i.val) (bd i).1 (bd i).2 a b (phys f) (phys g) (fun z=>(R.read z).1)
      (physC f lfront) (physC g hfront) (fun t ht=>⟨Ftrue t ht,Gtrue t ht⟩)
      (fun t ht=>⟨congrArg Prod.fst (original f lfront t ht).2.2,
        congrArg Prod.fst (original g hfront t ht).2.2⟩) ⟨t₀.val,hm,pp⟩
    intro t ht
    have y := congrArg (fun p=>(R.read p).2) (together t.val ht)
    rw [(original f lfront t.val ht).2.2,(original g hfront t.val ht).2.2] at y
    change f (clip t.val)=g (clip t.val) at y
    rwa [clip_eq t] at y
  · let J := Ioo a b
    let w (t : ℝ) := f (clip t)-g (clip t)
    have wc : Continuous w := (f.continuous.comp (original_actual_slab_clamped_time_is_continuous a b ab.le)).sub
      (g.continuous.comp (original_actual_slab_clamped_time_is_continuous a b ab.le))
    have nz (t : ℝ) (ht : t∈J) : w t≠0 :=
      fun zero=>touch ⟨clip t,by
        have same := original_actual_slab_time_reads_itself ab.le (⟨t,ht.1.le,ht.2.le⟩ : Icc a b)
        exact congrArg Subtype.val same ▸ ht,sub_eq_zero.mp zero⟩
    have pre : IsPreconnected (w '' J) := isPreconnected_Ioo.image _ wc.continuousOn
    have sides : w '' J⊆Iio 0∪Ioi 0 := by
      rintro _ ⟨t,ht,rfl⟩
      exact (lt_or_gt_of_ne (nz t ht)).imp id id
    by_cases negative : ∃t∈J,w t<0
    · left
      have dis : Disjoint (Iio (0:ℝ)) (Ioi 0) := by
        apply Set.disjoint_left.mpr
        intro z a b
        exact lt_asymm (show z<0 from a) (show (0:ℝ)<z from b)
      obtain ⟨t,ht,neg⟩ := negative
      have out := pre.subset_left_of_subset_union isOpen_Iio isOpen_Ioi dis sides ⟨w t,⟨t,ht,rfl⟩,neg⟩
      intro s hs
      have p : w s.val<0 := out ⟨s.val,hs,rfl⟩
      change f (clip s.val)-g (clip s.val)<0 at p
      rw [clip_eq s,sub_lt_zero] at p
      exact p
    · right; right
      intro s hs
      have hp : 0<w s.val := (lt_or_gt_of_ne (nz s.val hs)).resolve_left (fun h=>negative ⟨s.val,hs,h⟩)
      change 0<f (clip s.val)-g (clip s.val) at hp
      rwa [clip_eq s,sub_pos] at hp

#print axioms the_original_angular_real_crossing_set_is_finite
#print axioms ActualProjectedAngularFaceRoster.the_actual_frontier_graphs_of_the_same_face_are_wholly_ordered_on_each_original_mark_free_slab
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

