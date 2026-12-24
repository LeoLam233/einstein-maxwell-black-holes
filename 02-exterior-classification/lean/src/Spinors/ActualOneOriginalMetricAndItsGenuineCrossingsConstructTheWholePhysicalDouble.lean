import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart
import integration_tod3.SpinActualOnePhysicalIsometryReadAtEachPointAutomaticallyPropagatesToEveryChartOfTheSameAtlas

/-! Construct the physical doubled atlas from its original interior
metric and its true smooth crossing metrics. Copies use the reflected
original charts. A copy/crossing transition is paid by the original
physical transition and the real reflection in that same crossing,
not by an independent compatibility law on the copy. The original
atlas is retained literally on the whole open half. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17500000

variable {M N I : Type*} [TopologicalSpace M] [TopologicalSpace N]

structure ActualSpinMetricDoubleRoom (M : Type*) [TopologicalSpace M] where
  chart : OpenPartialHomeomorph M SpaceModel
  gram : SpatialCov2
  positive : ∀ y,y∈chart.target→0<(gram y).det
  smooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>gram y i j) chart.target

namespace ActualSpinMetricDoubleRoom

def compatibleAt (a b : ActualSpinMetricDoubleRoom M) (x : M) : Prop :=
  ContDiffAt ℝ ∞ (b.chart ∘ a.chart.symm) (a.chart x) ∧
    a.gram (a.chart x)=actualNativeSpatialMetricPull b.gram (b.chart ∘ a.chart.symm) (a.chart x)

theorem compatibleAt_refl (a : ActualSpinMetricDoubleRoom M) (x : M)
    (hx : x∈a.chart.source) : a.compatibleAt a x := by
  let y := a.chart x
  have eq : (a.chart ∘ a.chart.symm)=ᶠ[𝓝 y](id : SpaceModel→SpaceModel) :=
    (a.chart.open_target.eventually_mem (a.chart.map_source hx)).mono
      (fun z hz=>a.chart.right_inv hz)
  have J : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
    ext i j
    rw [actual_spatial_transfer_axis]
    change (if j=i then (1:ℝ) else 0)=_
    simp [Matrix.one_apply,eq_comm]
  refine ⟨contDiff_id.contDiffAt.congr_of_eventuallyEq eq,?_⟩
  unfold actualNativeSpatialMetricPull
  rw [eq.fderiv_eq,eq.eq_of_nhds,fderiv_id,J,Matrix.transpose_one,one_mul,mul_one]
  rfl

theorem compatibleAt_trans (a b c : ActualSpinMetricDoubleRoom M) (x : M)
    (xa : x∈a.chart.source) (xb : x∈b.chart.source)
    (ab : a.compatibleAt b x) (bc : b.compatibleAt c x) : a.compatibleAt c x := by
  let F := b.chart ∘ a.chart.symm
  let G := c.chart ∘ b.chart.symm
  let y := a.chart x
  have v : F y=b.chart x := congrArg b.chart (a.chart.left_inv xa)
  have gs : ContDiffAt ℝ ∞ G (F y) := by
    rw [v]
    exact bc.1
  let W := a.chart.target ∩ a.chart.symm ⁻¹' b.chart.source
  have wo : IsOpen W :=
    a.chart.symm.continuousOn.isOpen_inter_preimage a.chart.open_target b.chart.open_source
  have yw : y∈W := by
    refine ⟨a.chart.map_source xa,?_⟩
    change a.chart.symm (a.chart x)∈b.chart.source
    rwa [a.chart.left_inv xa]
  have eq : (c.chart ∘ a.chart.symm)=ᶠ[𝓝 y]G ∘ F := (wo.eventually_mem yw).mono
    (fun z hz=>congrArg c.chart (b.chart.left_inv hz.2).symm)
  have q : b.gram (F y)=actualNativeSpatialMetricPull c.gram G (F y) := by
    rw [v]
    exact bc.2
  refine ⟨(gs.comp y ab.1).congr_of_eventuallyEq eq,?_⟩
  calc
    a.gram y=actualNativeSpatialMetricPull b.gram F y := ab.2
    _=actualNativeSpatialMetricPull (actualNativeSpatialMetricPull c.gram G) F y := by
        let J := actualSpatialTransferMatrix (fderiv ℝ F y)
        change J.transpose*b.gram (F y)*J=
          J.transpose*actualNativeSpatialMetricPull c.gram G (F y)*J
        rw [q]
    _=actualNativeSpatialMetricPull c.gram (G ∘ F) y :=
      actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
        c.gram F G y (ab.1.differentiableAt (by simp)) (gs.differentiableAt (by simp))
    _=actualNativeSpatialMetricPull c.gram (c.chart ∘ a.chart.symm) y := by
        unfold actualNativeSpatialMetricPull
        rw [eq.fderiv_eq,eq.eq_of_nhds]

def copy (a : ActualSpinMetricDoubleRoom M) (ρ : M≃ₜ M) : ActualSpinMetricDoubleRoom M where
  chart := ρ.toOpenPartialHomeomorph.trans a.chart
  gram := a.gram
  positive := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact a.positive y hy.1
  smooth := by
    intro i j
    rw [OpenPartialHomeomorph.trans_target]
    exact (a.smooth i j).mono inter_subset_left

theorem copy_source (a : ActualSpinMetricDoubleRoom M) (ρ : M≃ₜ M) :
    (a.copy ρ).chart.source=ρ ⁻¹' a.chart.source := by
  rw [copy,OpenPartialHomeomorph.trans_source]
  simp

theorem compatibleAt_copy (a b : ActualSpinMetricDoubleRoom M) (ρ : M≃ₜ M) (x : M) :
    (a.copy ρ).compatibleAt (b.copy ρ) x ↔ a.compatibleAt b (ρ x) := by
  have F : (b.copy ρ).chart ∘ (a.copy ρ).chart.symm=b.chart ∘ a.chart.symm := by
    funext y
    change b.chart (ρ (ρ.symm (a.chart.symm y)))=b.chart (a.chart.symm y)
    rw [ρ.apply_symm_apply]
  unfold compatibleAt
  rw [F]
  exact Iff.rfl

theorem compatibleAt_uncopy (a : ActualSpinMetricDoubleRoom M) (ρ : M≃ₜ M)
    (inv : ∀ x,ρ (ρ x)=x) (x : M) :
    (a.copy ρ).compatibleAt a x ↔ a.compatibleAt (a.copy ρ) (ρ x) := by
  have symm (y : M) : ρ.symm y=ρ y := by
    apply ρ.injective
    rw [ρ.apply_symm_apply,inv]
  have F : a.chart ∘ (a.copy ρ).chart.symm = (a.copy ρ).chart ∘ a.chart.symm := by
    funext y
    change a.chart (ρ.symm (a.chart.symm y))=a.chart (ρ (a.chart.symm y))
    rw [symm]
  unfold compatibleAt
  rw [F]
  exact Iff.rfl

end ActualSpinMetricDoubleRoom

variable (U : Set M) (Uo : IsOpen U) [Nonempty U]

def actualSpinNativeOriginalDoubleInteriorRoom (e : U≃ₜ N)
    (C : ActualSpatialMetricAtlas N) (p : U) : ActualSpinMetricDoubleRoom M where
  chart := actualSpinOriginalChartInThePositiveHalf U Uo e C p
  gram := C.metric (e p)
  positive := by
    rw [actual_spin_the_original_positive_chart_keeps_its_whole_written_target]
    exact C.metricPositive (e p)
  smooth := by
    intro i j
    rw [actual_spin_the_original_positive_chart_keeps_its_whole_written_target]
    exact C.metricSmooth (e p) i j

theorem actual_spin_the_original_interior_double_rooms_have_their_unchanged_old_compatibility
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (cr : ∀ p q x,x∈(C.chart p).source→x∈(C.chart q).source→
      ContDiffAt ℝ ∞ (fun y=>C.chart q ((C.chart p).symm y)) (C.chart p x))
    (p q : U) (x : M) :
    let Y := actualSpinNativeOriginalDoubleInteriorRoom U Uo e C
    x∈(Y p).chart.source → x∈(Y q).chart.source → x∈U ∧ (Y p).compatibleAt (Y q) x := by
  intro Y xp xq
  let J := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  have s : J.source=univ := Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have t : J.target=U := ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo
  have P (r : U) (hx : x∈(Y r).chart.source) :
      x∈J.target ∧ e (J.symm x)∈(C.chart (e r)).source := by
    change x∈J.target ∩ J.symm ⁻¹' (e.toOpenPartialHomeomorph.trans (C.chart (e r))).source at hx
    refine ⟨hx.1,?_⟩
    have z : J.symm x∈(e.toOpenPartialHomeomorph.trans (C.chart (e r))).source := hx.2
    rw [OpenPartialHomeomorph.trans_source] at z
    exact z.2
  have eq : (Y q).chart ∘ (Y p).chart.symm=(fun y=>C.chart (e q) ((C.chart (e p)).symm y)) := by
    funext y
    let z := e.symm ((C.chart (e p)).symm y)
    change C.chart (e q) (e (J.symm (J z)))=_
    rw [J.left_inv (s.symm ▸ mem_univ z)]
    change C.chart (e q) (e (e.symm ((C.chart (e p)).symm y)))=_
    rw [e.apply_symm_apply]
  refine ⟨?_,?_⟩
  · rw [←t]
    exact (P p xp).1
  · unfold ActualSpinMetricDoubleRoom.compatibleAt
    rw [eq]
    exact ⟨cr (e p) (e q) (e (J.symm x)) (P p xp).2 (P q xq).2,
      C.metricTransition (e p) (e q) (e (J.symm x)) ⟨(P p xp).2,(P q xq).2⟩⟩

theorem actual_spin_the_one_original_metric_and_its_smooth_true_crossing_rooms_construct_the_doubled_atlas_and_its_actual_isometry
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (cr : ∀ p q x,x∈(C.chart p).source→x∈(C.chart q).source→
      ContDiffAt ℝ ∞ (fun y=>C.chart q ((C.chart p).symm y)) (C.chart p x))
    (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x) (sep : ∀ x∈U,ρ x∉U)
    (K : I→ActualSpinMetricDoubleRoom M)
    (cover : ∀ x,x∉U→ρ x∉U→∃ i,x∈(K i).chart.source)
    (disj : Pairwise fun i j=>Disjoint (K i).chart.source (K j).chart.source)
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
      ∀ i x,x∉U→ρ x∉U→x∈(K i).chart.source→A.chart x=(K i).chart ∧ A.metric x=(K i).gram := by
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
      | inr j =>
        by_cases g : i=j
        · subst j
          exact (K i).compatibleAt_refl x hp
        · exact (Set.disjoint_left.mp (disj g) hp hq).elim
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
  have seam (i : I) (x : M) (hx : x∉U) (hr : ρ x∉U) (xi : x∈(K i).chart.source) :
      A.chart x=(K i).chart ∧ A.metric x=(K i).gram := by
    let j := Classical.choose (cover x hx hr)
    have xj : x∈(K j).chart.source := Classical.choose_spec (cover x hx hr)
    have eq : j=i := by
      by_contra ne
      exact Set.disjoint_left.mp (disj ne) xj xi
    have Pi : pick x=.inr j := by simp only [pick,dite_eq_right hx,dite_eq_right hr,j]
    change (own (pick x)).chart=(K i).chart ∧ (own (pick x)).gram=(K i).gram
    rw [Pi,eq]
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
    · let i := Classical.choose (cover x hx hr)
      have xi : x∈(K i).chart.source := Classical.choose_spec (cover x hx hr)
      obtain ⟨ac,am⟩ := seam i x hx hr xi
      refine ⟨x,x,ac.symm ▸ xi,ac.symm ▸ keep i x xi,?_⟩
      rw [ac,am]
      exact reflection i x xi

#print axioms ActualSpinMetricDoubleRoom.compatibleAt_trans
#print axioms actual_spin_the_one_original_metric_and_its_smooth_true_crossing_rooms_construct_the_doubled_atlas_and_its_actual_isometry
end
end EMClassification.Tod3.SpinEnd
