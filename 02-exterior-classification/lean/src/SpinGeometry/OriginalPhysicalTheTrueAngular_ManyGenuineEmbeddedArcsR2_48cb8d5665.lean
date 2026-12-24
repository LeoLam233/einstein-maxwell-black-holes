import C30RSeatSpin.OriginalPhysicalEveryComplementaryFaceOfTheSameFiniteAngularContoursLiesInOneGenuinePlanarRoomR2

/-! The actual physical contour has no false repetitions within one angular
turn. Mark its finite real crossings in the original chart and retain the
actual ordered parameter intervals between them. The corresponding closed
arcs are genuine embedded compact intervals on the original angular surface. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000

variable {X : Type*} [TopologicalSpace X]

namespace ActualOriginalNativeAngularDiscSeed
variable (D : ActualOriginalNativeAngularDiscSeed X)

theorem the_actual_contour_circle_does_not_repeat_inside_a_single_real_turn
    {r u v : ℝ} (r₀ : 0<r) (rh : r≤D.limit)
    (h₁ : -(2*Real.pi)<u-v) (h₂ : u-v<2*Real.pi)
    (equal : D.realCircle r u=D.realCircle r v) : u=v := by
  have vu : D.chart (D.realCircle r u)=D.realCircleColumn r u :=
    (D.same_real_circle_stays_in_its_chart_and_reads_its_native_columns r₀.le rh u).2
  have vv : D.chart (D.realCircle r v)=D.realCircleColumn r v :=
    (D.same_real_circle_stays_in_its_chart_and_reads_its_native_columns r₀.le rh v).2
  have row := vu.symm.trans ((congrArg D.chart equal).trans vv)
  have x := congrArg Prod.fst row
  have y := congrArg Prod.snd row
  change (D.chart D.center).1+r*Real.cos u=(D.chart D.center).1+r*Real.cos v at x
  change (D.chart D.center).2+r*Real.sin u=(D.chart D.center).2+r*Real.sin v at y
  have c := mul_left_cancel₀ r₀.ne' (add_left_cancel x)
  have s := mul_left_cancel₀ r₀.ne' (add_left_cancel y)
  have z : Real.cos (u-v)=1 := by
    rw [Real.cos_sub,c,s,←pow_two,←pow_two,Real.cos_sq_add_sin_sq]
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).1 z)

theorem the_same_finite_physical_circle_mark_set_has_only_finitely_many_true_parameter_visits
    {r : ℝ} (r₀ : 0<r) (rh : r≤D.limit) (W : Set X) (Wf : W.Finite) :
    {u | u∈Icc (0:ℝ) (2*Real.pi) ∧ D.realCircle r u∈W}.Finite := by
  let T := {u | u∈Ico (0:ℝ) (2*Real.pi) ∧ D.realCircle r u∈W}
  have TF : (D.realCircle r '' T).Finite :=
    Wf.subset (by rintro _ ⟨u,hu,rfl⟩; exact hu.2)
  have h : T.Finite := TF.of_finite_image (by
    intro u hu v hv e
    exact D.the_actual_contour_circle_does_not_repeat_inside_a_single_real_turn r₀ rh
      (by linarith [hu.1.1,hv.1.2]) (by linarith [hu.1.2,hv.1.1]) e)
  apply (h.union (Set.finite_singleton (2*Real.pi))).subset
  intro t ht
  by_cases h : t<2*Real.pi
  · exact Or.inl ⟨⟨ht.1.1,h⟩,ht.2⟩
  · exact Or.inr (le_antisymm ht.1.2 (le_of_not_gt h))

theorem every_native_arc_shorter_than_one_turn_is_a_true_compact_embedded_original_arc
    [T2Space X] {r l h : ℝ} (r₀ : 0<r) (rh : r≤D.limit) (short : h-l<2*Real.pi) :
    ∃ e : (Icc l h) ≃ₜ (D.realCircle r '' Icc l h),
      ∀u,(e u).val=D.realCircle r u.val := by
  let f (u : Icc l h) : D.realCircle r '' Icc l h := ⟨D.realCircle r u.val,⟨u.val,u.property,rfl⟩⟩
  have inj : Injective f := by
    intro u v e
    apply Subtype.ext
    exact D.the_actual_contour_circle_does_not_repeat_inside_a_single_real_turn r₀ rh
      (by linarith [u.property.1,v.property.2]) (by linarith [u.property.2,v.property.1]) (congrArg Subtype.val e)
  have onto : Surjective f := by
    rintro ⟨y,⟨u,hu,eq⟩⟩
    exact ⟨⟨u,hu⟩,Subtype.ext eq⟩
  let E := Equiv.ofBijective f ⟨inj,onto⟩
  letI : CompactSpace (Icc l h) := isCompact_iff_compactSpace.mp isCompact_Icc
  have cont : Continuous E :=
    (((D.true_real_circle_is_continuous_and_its_actual_set_is_compact r₀.le rh).1).comp continuous_subtype_val).subtype_mk _
  exact ⟨cont.homeoOfEquivCompactToT2,fun _=>rfl⟩

end ActualOriginalNativeAngularDiscSeed

def OriginalAngularMarkedParameterGaps (S : Set ℝ) : Set (ℝ×ℝ) :=
  {p | p.1∈S ∧ p.2∈S ∧ p.1<p.2 ∧ Disjoint (Ioo p.1 p.2) S}

private theorem the_true_finite_marks_have_a_consecutive_gap_at_every_nonmarked_interior_parameter
    {S : Set ℝ} (f : S.Finite) {t : ℝ} (ht : t∉S)
    {a b : ℝ} (ha : a∈S) (hb : b∈S) (lt : a<t) (gt : t<b) :
    ∃ p∈OriginalAngularMarkedParameterGaps S,t∈Ioo p.1 p.2 := by
  classical
  let L := f.toFinset.filter fun u=>u<t
  let R := f.toFinset.filter fun u=>t<u
  have Ln : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr ha,lt⟩⟩
  have Rn : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr hb,gt⟩⟩
  let l := L.max' Ln
  let r := R.min' Rn
  obtain ⟨lS,lT⟩ := Finset.mem_filter.mp (Finset.max'_mem L Ln)
  obtain ⟨rS,rT⟩ := Finset.mem_filter.mp (Finset.min'_mem R Rn)
  refine ⟨(l,r),⟨f.mem_toFinset.mp lS,f.mem_toFinset.mp rS,lT.trans rT,?_⟩,lT,rT⟩
  apply Set.disjoint_left.mpr
  intro z hz zs
  rcases lt_trichotomy z t with zl|ze|zg
  · exact (not_le_of_gt hz.1) (Finset.le_max' L z (Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr zs,zl⟩))
  · exact ht (ze ▸ zs)
  · exact (not_le_of_gt hz.2) (Finset.min'_le R z (Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr zs,zg⟩))

theorem the_actual_angular_circle_is_covered_by_its_finite_marked_vertices_and_finitely_many_true_embedded_open_edges
    [T2Space X] (D : ActualOriginalNativeAngularDiscSeed X)
    {r : ℝ} (r₀ : 0<r) (rh : r≤D.limit) (W : Set X) (Wf : W.Finite) :
    let γ := D.realCircle r
    let C := D.actualContour r
    ∃ (S : Set ℝ) (G : Set (ℝ×ℝ)),S.Finite ∧ G.Finite ∧ S⊆Icc (0:ℝ) (2*Real.pi) ∧
      C=(γ '' S) ∪ ⋃ p∈G,γ '' Ioo p.1 p.2 ∧
      ∀ p∈G,p.1∈S ∧ p.2∈S ∧ p.1<p.2 ∧
        Disjoint (γ '' Ioo p.1 p.2) (W∪γ '' S) ∧
        (∃ e : (Icc p.1 p.2)≃ₜ (γ '' Icc p.1 p.2),∀ u,(e u).val=γ u.val) := by
  intro γ C
  let S : Set ℝ := ({0,Real.pi,2*Real.pi}:Set ℝ) ∪
    {t | t∈Icc (0:ℝ) (2*Real.pi) ∧ γ t∈W}
  let G := OriginalAngularMarkedParameterGaps S
  have anchors : ({0,Real.pi,2*Real.pi}:Set ℝ).Finite :=
    ((Set.finite_singleton (2*Real.pi)).insert Real.pi).insert 0
  have Sf : S.Finite := anchors.union
    (D.the_same_finite_physical_circle_mark_set_has_only_finitely_many_true_parameter_visits r₀ rh W Wf)
  have Ssub : S⊆Icc (0:ℝ) (2*Real.pi) := by
    intro u h
    rcases h with h|h
    · simp only [mem_insert_iff,mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl <;> constructor <;> linarith [Real.pi_pos]
    · exact h.1
  have Gf : G.Finite := (Sf.prod Sf).subset (fun _ h=>⟨h.1,h.2.1⟩)
  have m₀ : (0:ℝ)∈S := Or.inl (by simp)
  have mπ : Real.pi∈S := Or.inl (by simp)
  have m₂ : 2*Real.pi∈S := Or.inl (by simp)
  refine ⟨S,G,Sf,Gf,Ssub,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      by_cases mark : u∈S
      · exact Or.inl ⟨u,mark,rfl⟩
      · have low : 0<u := lt_of_le_of_ne hu.1 (fun e=>mark (e ▸ m₀))
        have high : u<2*Real.pi := lt_of_le_of_ne hu.2 (fun e=>mark (e.symm ▸ m₂))
        obtain ⟨p,hp,hu⟩ := the_true_finite_marks_have_a_consecutive_gap_at_every_nonmarked_interior_parameter
          Sf mark m₀ m₂ low high
        exact Or.inr (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,u,hu,rfl⟩⟩)
    · rintro (⟨u,hu,rfl⟩|h)
      · exact ⟨u,Ssub hu,rfl⟩
      · obtain ⟨p,h⟩ := mem_iUnion.mp h
        obtain ⟨hp,u,hu,rfl⟩ := mem_iUnion.mp h
        exact ⟨u,⟨(Ssub hp.1).1.trans hu.1.le,hu.2.le.trans (Ssub hp.2.1).2⟩,rfl⟩
  · intro p hp
    have inside := Ssub hp.1
    have top := Ssub hp.2.1
    have ht : p.2-p.1<2*Real.pi := by
      by_contra! le
      have lower : p.1=0 := by linarith [inside.1,top.2]
      have upper : p.2=2*Real.pi := by linarith [inside.1,top.2]
      exact Set.disjoint_left.mp hp.2.2.2 (show Real.pi∈Ioo p.1 p.2 from
        ⟨by rw [lower]; exact Real.pi_pos,by rw [upper]; linarith [Real.pi_pos]⟩) mπ
    refine ⟨hp.1,hp.2.1,hp.2.2.1,?_,D.every_native_arc_shorter_than_one_turn_is_a_true_compact_embedded_original_arc r₀ rh ht⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ (hW|⟨v,hv,e⟩)
    · have uI : u∈Icc (0:ℝ) (2*Real.pi) := ⟨inside.1.trans hu.1.le,hu.2.le.trans top.2⟩
      exact Set.disjoint_left.mp hp.2.2.2 hu (Or.inr ⟨uI,hW⟩)
    · have vu := Ssub hv
      have uv : u=v := D.the_actual_contour_circle_does_not_repeat_inside_a_single_real_turn r₀ rh
        (by linarith [inside.1,hu.1,vu.2]) (by linarith [hu.2,top.2,vu.1]) e.symm
      exact Set.disjoint_left.mp hp.2.2.2 hu (uv.symm ▸ hv)

#print axioms ActualOriginalNativeAngularDiscSeed.every_native_arc_shorter_than_one_turn_is_a_true_compact_embedded_original_arc
#print axioms the_actual_angular_circle_is_covered_by_its_finite_marked_vertices_and_finitely_many_true_embedded_open_edges
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

