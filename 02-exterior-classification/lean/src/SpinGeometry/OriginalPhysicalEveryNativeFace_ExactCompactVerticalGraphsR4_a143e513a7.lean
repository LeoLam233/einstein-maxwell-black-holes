import Mathlib.Analysis.Calculus.Deriv.MeanValue
import C30RSeatSpin.OriginalPhysicalEachActualFaceHasItsExactFiniteBoundaryArcsAndOneGenuinePlanarProjectionR3

/-! The actual closed arcs of one genuine angular face are cut only at
their own endpoints and the finitely many projected critical parameters.
On each resulting closed interval the very same projection is strictly
monotonic, even if a derivative vanishes at its endpoint. The coordinate
read is a homeomorphism and the transformed arc is the graph of its own
continuous height over the exact closed interval of projected coordinates.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

private theorem the_actual_closed_marked_parameter_interval_is_covered_by_its_finite_closed_gaps
    {S : Set ℝ} (Sf : S.Finite) {a b : ℝ} (ab : a<b) (aS : a∈S) (bS : b∈S)
    (t : ℝ) (ht : t∈Icc a b) :
    ∃ p∈OriginalAngularMarkedParameterGaps S,t∈Icc p.1 p.2 := by
  classical
  by_cases last : t=b
  · subst t
    let L := Sf.toFinset.filter fun u=>u<b
    have Ln : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Sf.mem_toFinset.mpr aS,ab⟩⟩
    let l := L.max' Ln
    obtain ⟨lS,lb⟩ := Finset.mem_filter.mp (Finset.max'_mem L Ln)
    refine ⟨(l,b),⟨Sf.mem_toFinset.mp lS,bS,lb,?_⟩,lb.le,le_rfl⟩
    apply Set.disjoint_left.mpr
    intro u hu uS
    exact hu.1.not_ge (Finset.le_max' L u (Finset.mem_filter.mpr ⟨Sf.mem_toFinset.mpr uS,hu.2⟩))
  · have tb : t<b := lt_of_le_of_ne ht.2 last
    let L := Sf.toFinset.filter fun u=>u≤t
    let R := Sf.toFinset.filter fun u=>t<u
    have Ln : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Sf.mem_toFinset.mpr aS,ht.1⟩⟩
    have Rn : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Sf.mem_toFinset.mpr bS,tb⟩⟩
    let l := L.max' Ln
    let h := R.min' Rn
    obtain ⟨lS,lt⟩ := Finset.mem_filter.mp (Finset.max'_mem L Ln)
    obtain ⟨hS,th⟩ := Finset.mem_filter.mp (Finset.min'_mem R Rn)
    refine ⟨(l,h),⟨Sf.mem_toFinset.mp lS,Sf.mem_toFinset.mp hS,lt.trans_lt th,?_⟩,lt,th.le⟩
    apply Set.disjoint_left.mpr
    intro u hu uS
    by_cases ut : u≤t
    · exact hu.1.not_ge (Finset.le_max' L u (Finset.mem_filter.mpr ⟨Sf.mem_toFinset.mpr uS,ut⟩))
    · exact hu.2.not_ge (Finset.min'_le R u (Finset.mem_filter.mpr ⟨Sf.mem_toFinset.mpr uS,lt_of_not_ge ut⟩))

private theorem a_continuous_actual_projection_without_interior_tangencies_is_strictly_monotone_on_its_closed_parameter_window
    {f : ℝ→ℝ} {a b : ℝ} (fc : ContinuousOn f (Icc a b))
    (fd : ContinuousOn (deriv f) (Ioo a b)) (nonzero : ∀t∈Ioo a b,deriv f t≠0) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  by_cases plus : ∃t∈Ioo a b,0<deriv f t
  · have connected : IsPreconnected (deriv f '' Ioo a b) := isPreconnected_Ioo.image _ fd
    have sides : deriv f '' Ioo a b⊆Ioi 0∪Iio 0 := by
      rintro _ ⟨t,ht,rfl⟩
      rcases lt_or_gt_of_ne (nonzero t ht) with neg|pos
      · exact Or.inr neg
      · exact Or.inl pos
    have dis : Disjoint (Ioi (0:ℝ)) (Iio 0) := by
      apply Set.disjoint_left.mpr
      intro z hp hn
      have h : (0:ℝ)<z := hp
      have k : z<0 := hn
      exact (h.trans k).false
    obtain ⟨t,ht,tp⟩ := plus
    have right := connected.subset_left_of_subset_union isOpen_Ioi isOpen_Iio dis sides ⟨deriv f t,⟨t,ht,rfl⟩,tp⟩
    refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc a b) fc ?_)
    intro u hu
    rw [interior_Icc] at hu
    exact right ⟨u,hu,rfl⟩
  · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc a b) fc ?_)
    intro t ht
    rw [interior_Icc] at ht
    exact lt_of_le_of_ne (le_of_not_gt (fun h=>plus ⟨t,ht,h⟩)) (nonzero t ht)

/-- A real contour segment, still parametrized by its own original chart
variable, is a single vertical graph after this specified planar shear. -/
structure ActualNativeAngularVerticalGraph (γ : ℝ→E) (s a b : ℝ) where
  strictInterval : a<b
  mark : Icc a b ≃ₜ Icc (min ((γ a).1-s*(γ a).2) ((γ b).1-s*(γ b).2))
                               (max ((γ a).1-s*(γ a).2) ((γ b).1-s*(γ b).2))
  horizontal_exact : ∀ t,(mark t).val=(γ t.val).1-s*(γ t.val).2
  height : C(Icc (min ((γ a).1-s*(γ a).2) ((γ b).1-s*(γ b).2))
                  (max ((γ a).1-s*(γ a).2) ((γ b).1-s*(γ b).2)),ℝ)
  image_exact : (fun y : E=>(y.1-s*y.2,y.2)) '' (γ '' Icc a b) =
    range (fun t=>(t.val,height t))

private theorem the_same_true_projected_contour_window_is_its_exact_continuous_vertical_graph
    {γ : ℝ→E} {s a b : ℝ} (ab : a<b) (c : ContinuousOn γ (Icc a b))
    (letF : let f := fun t=>(γ t).1-s*(γ t).2
      StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) :
    Nonempty (ActualNativeAngularVerticalGraph γ s a b) := by
  let f (t : ℝ) := (γ t).1-s*(γ t).2
  let K := Icc a b
  let L := Icc (min (f a) (f b)) (max (f a) (f b))
  have fc : ContinuousOn f K := c.fst.sub (continuousOn_const.mul c.snd)
  have left : a∈K := ⟨le_rfl,ab.le⟩
  have right : b∈K := ⟨ab.le,le_rfl⟩
  have image : f '' K=L := by
    change f '' Icc a b=Icc (min (f a) (f b)) (max (f a) (f b))
    rcases letF with inc|dec
    · have M := inc.monotoneOn
      have sign := M left right ab.le
      have img := fc.image_Icc_of_monotoneOn ab.le M
      rw [min_eq_left sign,max_eq_right sign]
      exact img
    · have M := dec.antitoneOn
      have sign := M left right ab.le
      have img := fc.image_Icc_of_antitoneOn ab.le M
      rw [min_eq_right sign,max_eq_left sign]
      exact img
  have map (t : K) : f t.val∈L := image ▸ ⟨t.val,t.property,rfl⟩
  let w (t : K) : L := ⟨f t.val,map t⟩
  have inj : Injective w := by
    intro t u eq
    apply Subtype.ext
    have same : f t.val=f u.val := congrArg Subtype.val eq
    rcases letF with inc|dec
    · exact inc.injOn t.property u.property same
    · exact dec.injOn t.property u.property same
  have sur : Surjective w := by
    intro y
    obtain ⟨t,ht,eq⟩ : y.val∈f '' K := image.symm ▸ y.property
    exact ⟨⟨t,ht⟩,Subtype.ext eq⟩
  let B := Equiv.ofBijective w ⟨inj,sur⟩
  have bc : Continuous B := (continuousOn_iff_continuous_domRestrict.mp fc).subtype_mk map
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let Q := bc.homeoOfEquivCompactToT2
  have cc : Continuous (fun t : K=>γ t.val) := continuousOn_iff_continuous_domRestrict.mp c
  let H : C(L,ℝ) := ⟨fun t=>(γ (Q.symm t).val).2,continuous_snd.comp (cc.comp Q.symm.continuous)⟩
  refine ⟨⟨ab,Q,fun _=>rfl,H,?_⟩⟩
  ext y
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    let x : K := ⟨t,ht⟩
    refine ⟨Q x,Prod.ext rfl ?_⟩
    change (γ (Q.symm (Q x)).val).2=(γ x.val).2
    rw [Q.symm_apply_apply]
  · rintro ⟨u,rfl⟩
    refine ⟨γ (Q.symm u).val,⟨(Q.symm u).val,(Q.symm u).property,rfl⟩,Prod.ext ?_ rfl⟩
    change (Q (Q.symm u)).val=u.val
    rw [Q.apply_symm_apply]

theorem an_actual_compact_angular_boundary_curve_with_finite_projected_tangencies_is_a_finite_union_of_its_same_vertical_graphs
    (γ : ℝ→E) (s a b : ℝ) (ab : a<b)
    (c : ContinuousOn γ (Icc a b))
    (dc : ContinuousOn (deriv (fun t=>(γ t).1-s*(γ t).2)) (Icc a b))
    (finite : {t | t∈Icc a b ∧ deriv (fun t=>(γ t).1-s*(γ t).2) t=0}.Finite) :
    ∃ R : Set (ℝ×ℝ),R.Finite ∧ Icc a b=(⋃p∈R,Icc p.1 p.2) ∧
      ∀p∈R,Nonempty (ActualNativeAngularVerticalGraph γ s p.1 p.2) := by
  let f (t : ℝ) := (γ t).1-s*(γ t).2
  let T := {t | t∈Icc a b ∧ deriv f t=0}
  let S := insert a (insert b T)
  have sf : S.Finite := (finite.insert b).insert a
  have aS : a∈S := mem_insert _ _
  have bS : b∈S := mem_insert_of_mem _ (mem_insert _ _)
  let R := OriginalAngularMarkedParameterGaps S
  have rf : R.Finite := (sf.prod sf).subset (fun p hp=>⟨hp.1,hp.2.1⟩)
  have bound : S⊆Icc a b := by
    rintro t (rfl|rfl|h)
    · exact ⟨le_rfl,ab.le⟩
    · exact ⟨ab.le,le_rfl⟩
    · exact h.1
  have same : Icc a b=⋃ p∈R,Icc p.1 p.2 := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,pt⟩ := the_actual_closed_marked_parameter_interval_is_covered_by_its_finite_closed_gaps sf ab aS bS t ht
      exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,pt⟩⟩
    · intro ht
      obtain ⟨p,hp⟩ := mem_iUnion.mp ht
      obtain ⟨h,pt⟩ := mem_iUnion.mp hp
      exact ⟨(bound h.1).1.trans pt.1,pt.2.trans (bound h.2.1).2⟩
  refine ⟨R,rf,same,?_⟩
  intro p hp
  have sub : Icc p.1 p.2⊆Icc a b :=
    fun _ q=>⟨(bound hp.1).1.trans q.1,q.2.trans (bound hp.2.1).2⟩
  have N : ∀t∈Ioo p.1 p.2,deriv f t≠0 := by
    intro t ht zero
    exact Set.disjoint_left.mp hp.2.2.2 ht (Or.inr (Or.inr ⟨sub (Ioo_subset_Icc_self ht),zero⟩))
  have d : ContinuousOn f (Icc p.1 p.2) := (c.fst.sub (continuousOn_const.mul c.snd)).mono sub
  exact the_same_true_projected_contour_window_is_its_exact_continuous_vertical_graph hp.2.2.1 (c.mono sub)
    (a_continuous_actual_projection_without_interior_tangencies_is_strictly_monotone_on_its_closed_parameter_window
      d (dc.mono (Ioo_subset_Icc_self.trans sub)) N)

theorem ActualOriginalAngularFaceBoundaryPrice.the_original_face_arc_is_covered_by_its_finite_actual_vertical_graphs
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ} {F : Set X}
    (B : ActualOriginalAngularFaceBoundaryPrice P D r F)
    (native : ∀i,(D i).chart=chartAt E (D i).center)
    (bounds : ∀i : ↥P,0<r i.val ∧ r i.val≤(D i.val).limit)
    (i : ↥P) (p : ℝ×ℝ) (ep : p∈B.edge i) :
    let γ := (D B.chartOwner.val).chart ∘ (D i.val).realCircle (r i.val)
    ∃ R : Set (ℝ×ℝ),R.Finite ∧ Icc p.1 p.2=(⋃q∈R,Icc q.1 q.2) ∧
      ∀q∈R,Nonempty (ActualNativeAngularVerticalGraph γ B.proj q.1 q.2) := by
  intro γ
  have smooth (t : ℝ) (ht : t∈Icc p.1 p.2) : ContDiffAt ℝ ∞ γ t := by
    have read : (D i.val).realCircle (r i.val) t∈frontier F := by
      rw [B.nativeBoundary]
      exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨ep,t,ht,rfl⟩⟩⟩)
    exact (the_same_original_contour_is_smooth_and_regular_in_any_receiving_actual_angular_chart
      (D B.chartOwner.val) (D i.val) (native B.chartOwner.val) (native i.val) (r i.val) t
      (bounds i).1 (bounds i).2 (B.chartOfClosure read.1)).1
  have c : ContinuousOn γ (Icc p.1 p.2) :=
    fun t ht=>(smooth t ht).continuousAt.continuousWithinAt
  have dc : ContinuousOn (deriv (fun t=>(γ t).1-B.proj*(γ t).2)) (Icc p.1 p.2) := by
    intro t ht
    have sm := smooth t ht
    have Psm : ContDiffAt ℝ ∞ (fun t=>(γ t).1-B.proj*(γ t).2) t :=
      sm.fst.sub (contDiffAt_const.mul sm.snd)
    exact (Psm.derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt
  exact an_actual_compact_angular_boundary_curve_with_finite_projected_tangencies_is_a_finite_union_of_its_same_vertical_graphs
    γ B.proj p.1 p.2 (B.edgesEmbedded i p ep).1 c dc (B.arcCritical i p ep).1

#print axioms an_actual_compact_angular_boundary_curve_with_finite_projected_tangencies_is_a_finite_union_of_its_same_vertical_graphs
#print axioms ActualOriginalAngularFaceBoundaryPrice.the_original_face_arc_is_covered_by_its_finite_actual_vertical_graphs
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

