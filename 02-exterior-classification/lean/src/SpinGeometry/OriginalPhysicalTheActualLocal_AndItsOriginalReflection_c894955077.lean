import integration_tod3.SpinActualOneOriginalMetricAndItsGenuineCrossingsConstructTheWholePhysicalDouble

/-! The finite-face points need not be contained in one chart for an
entire spherical component. On the very same doubled space, crossing
rooms may overlap provided the metric and the smooth native coordinate
change agree there. Every seam point retains one of its given physical
rooms. The original positive charts and the literal reflected charts
outside the seam retain exactly their old Gram. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M N I : Type*} [TopologicalSpace M] [TopologicalSpace N]
variable (U : Set M) (Uo : IsOpen U) [Nonempty U]


theorem actual_spin_the_one_original_metric_and_its_true_locally_overlapping_crossings_construct_the_exact_doubled_atlas_and_actual_isometry
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (cr : ∀ p q x,x∈(C.chart p).source→x∈(C.chart q).source→
      ContDiffAt ℝ ∞ (fun y=>C.chart q ((C.chart p).symm y)) (C.chart p x))
    (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x) (sep : ∀ x∈U,ρ x∉U)
    (K : I→ActualSpinMetricDoubleRoom M)
    (cover : ∀ x,x∉U→ρ x∉U→∃ i,x∈(K i).chart.source)
    (overlap : ∀ i j x,x∈(K i).chart.source→x∈(K j).chart.source→
      (K i).compatibleAt (K j) x)
    (keep : ∀ i x,x∈(K i).chart.source→ρ x∈(K i).chart.source)
    (reflection : ∀ i x,x∈(K i).chart.source→(K i).compatibleAt ((K i).copy ρ) x) :
    let O := actualSpinNativeOriginalDoubleInteriorRoom U Uo e C
    (∀ i p x,x∈(K i).chart.source→x∈(O p).chart.source→
      (O p).compatibleAt (K i) x ∧ (K i).compatibleAt (O p) x) →
    ∃ A : ActualSpatialMetricAtlas M,Nonempty (ActualNativeSpatialIsometry A ρ) ∧
      (∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p ∧
        A.metric p.val=C.metric (e p)) ∧
      (∀ p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf U Uo e C p) ∧
      A.metric (ρ p.val)=C.metric (e p)) ∧
    (∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) ∧
      ∀ x,x∉U→ρ x∉U→∃ i,x∈(K i).chart.source ∧
      A.chart x=(K i).chart ∧ A.metric x=(K i).gram := by
  classical
  intro O original
  let S : Bool×U→ActualSpinMetricDoubleRoom M
    | (false,p)=>O p
    | (true,p)=>(O p).copy ρ
  have left (p : U) (x : M) (h : x∈(O p).chart.source) : x∈U :=
    (actual_spin_the_original_interior_double_rooms_have_their_unchanged_old_compatibility U Uo e C cr p p x h h).1
  have fromOriginal (p q : U) (x : M) (a : x∈(O p).chart.source) (b : x∈(O q).chart.source) :
      (O p).compatibleAt (O q) x :=
    (actual_spin_the_original_interior_double_rooms_have_their_unchanged_old_compatibility U Uo e C cr p q x a b).2
  have within (p q : Bool×U) (x : M) (xp : x∈(S p).chart.source) (xq : x∈(S q).chart.source) :
      (S p).compatibleAt (S q) x := by
    rcases p with ⟨_|_,p⟩ <;> rcases q with ⟨_|_,q⟩
    · exact fromOriginal p q x xp xq
    · change x∈((O q).copy ρ).chart.source at xq
      rw [ActualSpinMetricDoubleRoom.copy_source] at xq
      exact (sep x (left p x xp) (left q (ρ x) xq)).elim
    · change x∈((O p).copy ρ).chart.source at xp
      rw [ActualSpinMetricDoubleRoom.copy_source] at xp
      exact (sep x (left q x xq) (left p (ρ x) xp)).elim
    · change x∈((O p).copy ρ).chart.source at xp
      change x∈((O q).copy ρ).chart.source at xq
      rw [ActualSpinMetricDoubleRoom.copy_source] at xp xq
      exact ((O p).compatibleAt_copy (O q) ρ x).mpr (fromOriginal p q (ρ x) xp xq)
  have cross (p : Bool×U) (i : I) (x : M) (xp : x∈(S p).chart.source) (xi : x∈(K i).chart.source) :
      (S p).compatibleAt (K i) x ∧ (K i).compatibleAt (S p) x := by
    rcases p with ⟨b,p⟩
    cases b
    · exact original i p x xi xp
    · change x∈((O p).copy ρ).chart.source at xp
      have pr : ρ x∈(O p).chart.source := by
        change x∈ρ ⁻¹' ((O p).chart.source)
        rwa [←ActualSpinMetricDoubleRoom.copy_source]
      have ri : ρ x∈(K i).chart.source := keep i x xi
      obtain ⟨L,R⟩ := original i p (ρ x) ri pr
      have L' := ((O p).compatibleAt_copy (K i) ρ x).mpr L
      have R' := ((K i).compatibleAt_copy (O p) ρ x).mpr R
      have bi : x∈((K i).copy ρ).chart.source := by
        rw [ActualSpinMetricDoubleRoom.copy_source]
        exact ri
      exact ⟨ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x xp bi L'
          (((K i).compatibleAt_uncopy ρ inv x).mpr (reflection i (ρ x) ri)),
        ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x xi bi (reflection i x xi) R'⟩
  let own : (Bool×U)⊕I→ActualSpinMetricDoubleRoom M := Sum.elim S K
  let pick : M→(Bool×U)⊕I := fun x=>if a : x∈U then .inl (false,⟨x,a⟩)
    else if b : ρ x∈U then .inl (true,⟨ρ x,b⟩) else .inr (Classical.choose (cover x a b))
  have pos (p : U) : pick p.val=.inl (false,p) := by
    simp only [pick,dite_eq_left p.property]
  have neg (p : U) : pick (ρ p.val)=.inl (true,p) := by
    have hn := sep p.val p.property
    simp only [pick,dite_eq_right hn,inv,dite_eq_left p.property]
  have source (x : M) : x∈(own (pick x)).chart.source := by
    by_cases h : x∈U
    · let p : U := ⟨x,h⟩
      change p.val∈(own (pick p.val)).chart.source
      rw [pos]
      exact actual_spin_the_original_positive_chart_contains_its_actual_center U Uo e C p
    · by_cases k : ρ x∈U
      · let p : U := ⟨ρ x,k⟩
        have eq : ρ p.val=x := inv x
        rw [←eq,neg]
        change ρ p.val∈((O p).copy ρ).chart.source
        rw [ActualSpinMetricDoubleRoom.copy_source]
        change ρ (ρ p.val)∈(O p).chart.source
        rw [inv]
        exact actual_spin_the_original_positive_chart_contains_its_actual_center U Uo e C p
      · have eq : pick x=.inr (Classical.choose (cover x h k)) := by
          simp only [pick,dite_eq_right h,dite_eq_right k]
        rw [eq]
        exact Classical.choose_spec (cover x h k)
  have glue (p q : (Bool×U)⊕I) (x : M) (hp : x∈(own p).chart.source) (hq : x∈(own q).chart.source) :
      (own p).compatibleAt (own q) x := by
    cases p with
    | inl p =>
      cases q with
      | inl q => exact within p q x hp hq
      | inr j => exact (cross p j x hp hq).1
    | inr i =>
      cases q with
      | inl q => exact (cross q i x hq hp).2
      | inr j => exact overlap i j x hp hq
  let A : ActualSpatialMetricAtlas M := {
    chart:=fun p=>(own (pick p)).chart, memSource:=source, metric:=fun p=>(own (pick p)).gram,
    metricPositive:=fun p=>(own (pick p)).positive, metricSmooth:=fun p=>(own (pick p)).smooth,
    transitionDiff:=fun p q x h=>(glue (pick p) (pick q) x h.1 h.2).1.differentiableAt (by simp),
    metricTransition:=fun p q x h=>(glue (pick p) (pick q) x h.1 h.2).2 }
  have reg (p : U) : A.chart p.val=(O p).chart ∧ A.metric p.val=(O p).gram := by
    change (own (pick p.val)).chart=(O p).chart ∧ (own (pick p.val)).gram=(O p).gram
    rw [pos]
    exact ⟨rfl,rfl⟩
  have copy (p : U) : A.chart (ρ p.val)=((O p).copy ρ).chart ∧ A.metric (ρ p.val)=(O p).gram := by
    change (own (pick (ρ p.val))).chart=((O p).copy ρ).chart ∧ (own (pick (ρ p.val))).gram=(O p).gram
    rw [neg]
    exact ⟨rfl,rfl⟩
  have tr (p q x : M) (xp : x∈(A.chart p).source) (xq : x∈(A.chart q).source) :
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x) := (glue (pick p) (pick q) x xp xq).1
  have seam (x : M) (hx : x∉U) (hr : ρ x∉U) :
      ∃ i,x∈(K i).chart.source ∧ A.chart x=(K i).chart ∧ A.metric x=(K i).gram := by
    let j := Classical.choose (cover x hx hr)
    have xj : x∈(K j).chart.source := Classical.choose_spec (cover x hx hr)
    have Pi : pick x=.inr j := by simp only [pick,dite_eq_right hx,dite_eq_right hr,j]
    refine ⟨j,xj,?_⟩
    change (own (pick x)).chart=(K j).chart ∧ (own (pick x)).gram=(K j).gram
    rw [Pi]
    exact ⟨rfl,rfl⟩
  refine ⟨A,⟨actual_spin_one_genuine_local_reflection_pair_at_each_point_forces_the_exact_metric_isometry_in_every_actual_chart
    A ρ tr ?_⟩,reg,copy,tr,seam⟩
  intro x
  by_cases hx : x∈U
  · let p : U := ⟨x,hx⟩
    have E : (A.chart (ρ x) ∘ ρ ∘ (A.chart x).symm)=ᶠ[𝓝 (A.chart x x)](id : SpaceModel→SpaceModel) := by
      filter_upwards [(A.chart x).open_target.eventually_mem ((A.chart x).map_source (A.memSource x))] with y hy
      change A.chart (ρ p.val) (ρ ((A.chart x).symm y))=y
      rw [(copy p).1]
      change (O p).chart (ρ (ρ ((A.chart x).symm y)))=y
      rw [inv,←(reg p).1]
      exact (A.chart x).right_inv hy
    exact actual_spin_the_original_and_copy_read_the_same_local_isometry_when_their_two_real_rooms_use_one_original_coordinate
      A ρ x (ρ x) x (A.memSource x) (A.memSource (ρ x)) E (by rw [(reg p).2,(copy p).2])
  · by_cases hr : ρ x∈U
    · let p : U := ⟨ρ x,hr⟩
      have rx : ρ p.val=x := inv x
      have ax : A.chart x=((O p).copy ρ).chart := rx ▸ (copy p).1
      have mx : A.metric x=(O p).gram := rx ▸ (copy p).2
      have E : (A.chart (ρ x) ∘ ρ ∘ (A.chart x).symm)=ᶠ[𝓝 (A.chart x x)](id : SpaceModel→SpaceModel) := by
        filter_upwards [(A.chart x).open_target.eventually_mem ((A.chart x).map_source (A.memSource x))] with y hy
        change A.chart p.val (ρ ((A.chart x).symm y))=y
        rw [(reg p).1,ax]
        change (O p).chart (ρ (ρ.symm ((O p).chart.symm y)))=y
        rw [ρ.apply_symm_apply]
        have q := (A.chart x).right_inv hy
        rw [ax] at q
        change (O p).chart (ρ (ρ.symm ((O p).chart.symm y)))=y at q
        rwa [ρ.apply_symm_apply] at q
      exact actual_spin_the_original_and_copy_read_the_same_local_isometry_when_their_two_real_rooms_use_one_original_coordinate
        A ρ x (ρ x) x (A.memSource x) (A.memSource (ρ x)) E (by rw [mx,(reg p).2])
    · obtain ⟨i,xi,ac,am⟩ := seam x hx hr
      refine ⟨x,x,ac.symm ▸ xi,ac.symm ▸ keep i x xi,?_⟩
      rw [ac,am]
      exact reflection i x xi

#print axioms actual_spin_the_one_original_metric_and_its_true_locally_overlapping_crossings_construct_the_exact_doubled_atlas_and_actual_isometry
end
end EMClassification.Tod3.SpinEnd
