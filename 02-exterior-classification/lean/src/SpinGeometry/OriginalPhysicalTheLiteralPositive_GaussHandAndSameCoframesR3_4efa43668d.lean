import C30RSeatSpin.OriginalPhysicalEachTruePositivePartOfTheFiniteCrossingTransfersItsOwnSingleOriginalChartHandR3
import C30RSeatSpin.OriginalPhysicalTheSameMarkedSpinAtlasHasItsOneOriginalHandThroughoutEveryEntireConnectedChartTarget
import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart

/-! At every point of the same true positive half, the unchanged
old chart, measured orientation and marked coframe are literal
readings of the actual original Gauss atlas. The sign relation is
the determinant of the actual doubled-chart transition itself. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic SpinEnd
open scoped Matrix Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]

theorem the_literal_positive_double_charts_have_the_original_mark_and_the_original_coframe_on_the_same_physical_target
    (A : ActualSpatialMetricAtlas X) (U : Set X) (Uo : IsOpen U) [Nonempty U]
    (e : U≃ₜ Q) (C : ActualSpatialMetricAtlas Q) (o : RestActualSpatialClosedOrientedTwo C)
    (F : ActualC30RMarkedSpinLift C)
    (hc : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (hm : ∀p : U,A.metric p.val=C.metric (e p))
    (cc : ∀q,SimplyConnectedSpace (C.chart q).source)
    (unit : ∀q y,y∈(C.chart q).target → o.sign q y*o.sign q y=1)
    (phys : ∀q y,F.coframe q y=actualPhysicalOrientedSpinCoframe (o.sign q y) (C.metric q y)) :
    let m (p : U) := o.sign (e p) (C.chart (e p) (e p))
    (∀p : U,(A.chart p.val).source⊆U) ∧ (∀p,m p=1 ∨ m p= -1) ∧
    (∀p q x : U,x.val∈(A.chart p.val).source→x.val∈(A.chart q.val).source→
      m q=m p*actualFiniteCrossingJacobianSign A p.val q.val x.val) ∧
    ∀p : U,∀y∈((A.restrictOpen U Uo).chart p).target,
      F.coframe (e p) y=actualPhysicalOrientedSpinCoframe (m p) (A.metric p.val y) := by
  intro m
  let B := A.restrictOpen U Uo
  let I := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  have read := actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C hc
  have marks := the_same_native_spin_lift_is_written_on_every_whole_physical_chart_with_its_already_selected_actual_centre_orientation
    o F cc unit phys
  have xread (p x : U) : A.chart p.val x.val=C.chart (e p) (e x) :=
    (A.restrictOpenChart_apply U Uo p x).symm.trans (read.1 p x)
  have germ (p q : U) (y : SpaceModel) (hy : y∈(B.chart p).target) :
      C.transition (e p) (e q)=ᶠ[𝓝 y]A.transition p.val q.val := by
    have t : (fun z=>B.chart q ((B.chart p).symm z))=C.transition (e p) (e q) := by
      funext z
      change B.chart q ((B.chart p).symm z)=C.chart (e q) ((C.chart (e p)).symm z)
      rw [read.1,read.2.1]
    rw [←t]
    exact A.restrictOpen_transition_germ U Uo p q y hy
  refine ⟨?_,fun p=>marks.1 (e p),?_,?_⟩
  · intro p x hx
    unfold actualSpinOriginalChartInThePositiveHalf at hc
    rw [hc p,OpenPartialHomeomorph.trans_source] at hx
    change x∈I.target∩_ at hx
    exact (ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo) ▸ hx.1
  · intro p q x hp hq
    have xp : x∈(B.chart p).source := by
      change x∈(A.restrictOpenChart U Uo p).source
      rw [A.restrictOpenChart_source U Uo p]
      exact hp
    have xq : x∈(B.chart q).source := by
      change x∈(A.restrictOpenChart U Uo q).source
      rw [A.restrictOpenChart_source U Uo q]
      exact hq
    have hpC : e x∈(C.chart (e p)).source := by
      have E := xp
      change x∈((A.restrictOpen U Uo).chart p).source at E
      rwa [read.2.2.2 p] at E
    have hqC : e x∈(C.chart (e q)).source := by
      have E := xq
      change x∈((A.restrictOpen U Uo).chart q).source at E
      rwa [read.2.2.2 q] at E
    let y := A.chart p.val x.val
    have yt : y∈(B.chart p).target := by
      change y∈(A.restrictOpenChart U Uo p).target
      have H : A.restrictOpenChart U Uo p x∈(A.restrictOpenChart U Uo p).target :=
        (B.chart p).map_source xp
      rw [A.restrictOpenChart_apply U Uo p x] at H
      exact H
    have J : actualSpatialJacobian (C.transition (e p) (e q)) (C.chart (e p) (e x))=
        actualSpatialJacobian (A.transition p.val q.val) y := by
      rw [←xread p x]
      exact congrArg actualSpatialTransferMatrix (germ p q y yt).fderiv_eq
    let d := (actualSpatialJacobian (A.transition p.val q.val) y).det
    have E := o.signChange (e p) (e q) (e x) ⟨hpC,hqC⟩
    change o.sign (e p) (C.chart (e p) (e x))*
      (actualSpatialJacobian (C.transition (e p) (e q)) (C.chart (e p) (e x))).det=
      o.sign (e q) (C.chart (e q) (e x))*
      |(actualSpatialJacobian (C.transition (e p) (e q)) (C.chart (e p) (e x))).det| at E
    rw [J,the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target
      o cc _ _ ((C.chart (e p)).map_source hpC),
      the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target
      o cc _ _ ((C.chart (e q)).map_source hqC)] at E
    change m p*d=m q*|d| at E
    obtain ⟨n,s⟩ := actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant A p.val q.val x.val hp hq
    have n' : d≠0 := n
    have s' : actualFiniteCrossingJacobianSign A p.val q.val x.val*|d|=d := s
    apply mul_right_cancel₀ (abs_ne_zero.mpr n')
    rw [←E,mul_assoc,s']
  · intro p y hy
    have H : y∈(C.chart (e p)).target := by
      rwa [←read.2.2.1 p]
    rw [hm p]
    exact marks.2 (e p) y H

#print axioms the_literal_positive_double_charts_have_the_original_mark_and_the_original_coframe_on_the_same_physical_target
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
