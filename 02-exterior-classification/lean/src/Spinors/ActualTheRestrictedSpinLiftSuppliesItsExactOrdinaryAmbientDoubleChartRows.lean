import integration_tod3.SpinActualRestrictedPhysicalLift
import integration_tod3.SpinActualFullSignedOverlapLift

/-!
On the true doubled manifold every ordinary chart belongs to its own one
open half. Its inverse, target and transition germ agree exactly with
the restricted atlas there. Thus an actual spin lift on the open
subtype supplies the full ambient ordinary-chart portion of the glued
spin bundle. Values defined outside that half play no role.
-/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M]

/-- The original physical spin data read on their own ambient chart
targets, not on a separately chosen atlas. -/
structure ActualSpinOrdinaryAmbientHalf
    (A : ActualSpatialMetricAtlas M) (U : Set M) where
  coframe : M→SpaceModel→SpinRealMatrix
  lift : M→M→M→NativeSpinQuaternion
  gram : ∀ p∈U,∀ y∈(A.chart p).target,
    (coframe p y).transpose*coframe p y=A.metric p y
  smoothFrame : ∀ p∈U,∀ i j,
    ContDiffOn ℝ ∞ (fun y=>coframe p y i j) (A.chart p).target
  unit : ∀ p q x,p∈U→q∈U→x∈(A.chart p).source→x∈(A.chart q).source→
    nativeSpinQNorm (lift p q x)=1
  identity : ∀ p x,p∈U→x∈(A.chart p).source→lift p p x=actualSpinQOne
  cocycle : ∀ p q r x,p∈U→q∈U→ r∈U→
    x∈(A.chart p).source→x∈(A.chart q).source→x∈(A.chart r).source→
    nativeSpinQProduct (lift q r x) (lift p q x)=lift p r x
  physical : ∀ p q x,p∈U→q∈U→x∈(A.chart p).source→x∈(A.chart q).source→
    coframe q (A.chart q x)*actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))=
      nativeSpinQMatrix (lift p q x)*coframe p (A.chart p x)
  smoothLift : ∀ p q,p∈U→q∈U→
    ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).1) (A.spinOverlap p q) ∧
    ∀ i,ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).2 i) (A.spinOverlap p q)

variable {U : Set M} (Uo : IsOpen U) [Nonempty U] {A : ActualSpatialMetricAtlas M}

private theorem actual_spin_ordinary_half_keeps_the_whole_chart_target
    (p : U) (pInside : (A.chart p.val).source⊆U) :
    ((A.restrictOpen U Uo).chart p).target=(A.chart p.val).target := by
  change (A.restrictOpenChart U Uo p).target=_
  rw [A.restrictOpenChart_target U Uo p]
  apply Subset.antisymm inter_subset_left
  intro y hy
  exact ⟨hy,pInside ((A.chart p.val).map_target hy)⟩

theorem actual_spin_the_true_open_half_lift_returns_all_ordinary_doubled_chart_rows_without_changing_any_restricted_spin_data
    (F : ActualC30RMarkedSpinLift (A.restrictOpen U Uo))
    (inside : ∀ p∈U,(A.chart p).source⊆U) :
    ∃ H : ActualSpinOrdinaryAmbientHalf A U,
      (∀ p : U,H.coframe p.val=F.coframe p) ∧
      ∀ p q x : U,H.lift p.val q.val x.val=F.lift p q x := by
  classical
  let C := A.restrictOpen U Uo
  let P (p : M) : SpaceModel→SpinRealMatrix := if h : p∈U then F.coframe ⟨p,h⟩ else 0
  let Q (p q x : M) : NativeSpinQuaternion :=
    if h : p∈U then if k : q∈U then if l : x∈U then F.lift ⟨p,h⟩ ⟨q,k⟩ ⟨x,l⟩
      else actualSpinQOne else actualSpinQOne else actualSpinQOne
  have pr (p : U) : P p.val=F.coframe p := dite_eq_left p.property
  have qr (p q x : U) : Q p.val q.val x.val=F.lift p q x := by
    simp only [Q,dite_eq_left p.property,dite_eq_left q.property,dite_eq_left x.property]
  have sr (p x : U) (h : x.val∈(A.chart p.val).source) : x∈(C.chart p).source := by
    change x∈(A.restrictOpenChart U Uo p).source
    rw [A.restrictOpenChart_source U Uo p]
    exact h
  have cr (p x : U) : C.chart p x=A.chart p.val x.val := A.restrictOpenChart_apply U Uo p x
  have ct (p : U) : (C.chart p).target=(A.chart p.val).target :=
    actual_spin_ordinary_half_keeps_the_whole_chart_target Uo p (inside p.val p.property)
  have cb (p : U) (y : SpaceModel) (h : y∈(A.chart p.val).target) :
      ((C.chart p).symm y).val=(A.chart p.val).symm y :=
    A.restrictOpenChart_inv_apply U Uo p y ((ct p).symm ▸ h)
  have cm (p q : U) (y : SpaceModel) (h : y∈(A.spinOverlap p.val q.val : Set SpaceModel)) :
      y∈(C.chart p).target∩(C.chart p).symm ⁻¹' (C.chart q).source := by
    have ht : y∈(C.chart p).target := (ct p).symm ▸ h.1
    refine ⟨ht,sr q ((C.chart p).symm y) ?_⟩
    rw [cb p y h.1]
    exact h.2
  have qc (p q : U) (y : SpaceModel) (h : y∈(A.chart p.val).target) :
      Q p.val q.val ((A.chart p.val).symm y)=F.lift p q ((C.chart p).symm y) := by
    rw [←cb p y h]
    exact qr p q ((C.chart p).symm y)
  let H : ActualSpinOrdinaryAmbientHalf A U := {
    coframe := P
    lift := Q
    gram := by
      intro p hp y hy
      let a : U := ⟨p,hp⟩
      change (P a.val y).transpose*P a.val y=C.metric a y
      rw [pr a]
      exact F.coframeMetric a y ((ct a).symm ▸ hy)
    smoothFrame := by
      intro p hp i j
      let a : U := ⟨p,hp⟩
      change ContDiffOn ℝ ∞ (fun y=>P a.val y i j) (A.chart a.val).target
      rw [←ct a,pr a]
      exact F.coframeSmooth a i j
    unit := by
      intro p q x hp hq xp xq
      let a : U := ⟨p,hp⟩
      let b : U := ⟨q,hq⟩
      let u : U := ⟨x,inside p hp xp⟩
      change nativeSpinQNorm (Q a.val b.val u.val)=1
      rw [qr a b u]
      exact F.unit a b u (sr a u xp) (sr b u xq)
    identity := by
      intro p x hp xp
      let a : U := ⟨p,hp⟩
      let u : U := ⟨x,inside p hp xp⟩
      change Q a.val a.val u.val=actualSpinQOne
      rw [qr a a u]
      exact F.identity a u (sr a u xp)
    cocycle := by
      intro p q r x hp hq hr xp xq xr
      let a : U := ⟨p,hp⟩
      let b : U := ⟨q,hq⟩
      let c : U := ⟨r,hr⟩
      let u : U := ⟨x,inside p hp xp⟩
      change nativeSpinQProduct (Q b.val c.val u.val) (Q a.val b.val u.val)=Q a.val c.val u.val
      rw [qr b c u,qr a b u,qr a c u]
      exact F.cocycle a b c u (sr a u xp) (sr b u xq) (sr c u xr)
    physical := by
      intro p q x hp hq xp xq
      let a : U := ⟨p,hp⟩
      let b : U := ⟨q,hq⟩
      let u : U := ⟨x,inside p hp xp⟩
      change P b.val (A.chart b.val u.val)*
        actualSpatialTransferMatrix (fderiv ℝ (A.transition a.val b.val) (A.chart a.val u.val))=
          nativeSpinQMatrix (Q a.val b.val u.val)*P a.val (A.chart a.val u.val)
      have reg := F.physical a b u (sr a u xp) (sr b u xq)
      have germ : C.transition a b=ᶠ[𝓝 (A.chart a.val u.val)] A.transition a.val b.val :=
        A.restrictOpen_transition_germ U Uo a b _ ((ct a).symm ▸ (A.chart p).map_source xp)
      rw [cr a u,cr b u,germ.fderiv_eq] at reg
      rw [pr a,pr b,qr a b u]
      exact reg
    smoothLift := by
      intro p q hp hq
      let a : U := ⟨p,hp⟩
      let b : U := ⟨q,hq⟩
      let V : Set SpaceModel := A.spinOverlap a.val b.val
      change ContDiffOn ℝ ∞ (fun y=>(Q a.val b.val ((A.chart a.val).symm y)).1) V ∧
        ∀ i,ContDiffOn ℝ ∞ (fun y=>(Q a.val b.val ((A.chart a.val).symm y)).2 i) V
      refine ⟨((F.smoothScalar a b).mono (fun y h=>cm a b y h)).congr (fun y h=>?_),
        fun i=>((F.smoothVector a b i).mono (fun y h=>cm a b y h)).congr (fun y h=>?_ )⟩
      · exact congrArg Prod.fst (qc a b y h.1)
      · exact congrArg (fun z : NativeSpinQuaternion=>z.2 i) (qc a b y h.1) }
  exact ⟨H,pr,qr⟩

#print axioms actual_spin_the_true_open_half_lift_returns_all_ordinary_doubled_chart_rows_without_changing_any_restricted_spin_data
end
end EMClassification.Tod3.SpinClifford
