import TOD4_ERNST_TWIST_CLOSED_COORD_R3
import TOD4_SELECTED_END_BOTH_POTENTIALS

/-! Integrate the real corrected twist over the actual DOC. The
local Poincaré covector is the same global bundle covector, and
simple connectedness is used only for the global primitive. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def actualCorrectedTwistTwo (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M → ℝ) : MetricField M :=
  fun y => actualOrientedDual o H.g (actualExteriorOne (fun z => H.g z (H.T z))) y -
    (2:ℝ) • ((a y) • actualOrientedDual o H.g H.F y - (b y) • H.F y)

theorem actualCorrectedTwistTwo_alternating
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside) (a b : M → ℝ) :
    IsAlternating (actualCorrectedTwistTwo H o a b) := by
  intro y u
  have hL := actualOrientedDual_isAlternating o H.g (actualExteriorOne (fun z => H.g z (H.T z))) y u
  have hG := actualOrientedDual_isAlternating o H.g H.F y u
  have hF := H.F_alt y u
  unfold actualCorrectedTwistTwo
  simp only [sub_apply,smul_apply,smul_eq_mul,hL,hG,hF,mul_zero,sub_zero]

theorem physicalOneCoord_actual_contract
    (H : ClassificationInput (M:=M) (S:=S)) (F : MetricField M)
    (p : M) (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target) (i : Ix4) :
    physicalOneCoord F H.T p z (eAxis i) =
      contractTwo (fun y a => writtenGenerator H.flow p y a) (coordTensor F p) z i := by
  let e := extChartAt STModel p
  let W : SpaceTimeModel → SpaceTimeModel := fun y =>
    mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm y) (H.T (e.symm y))
  have hV : writtenGenerator H.flow p z = W z := writtenGenerator_eq_actual H p z hz
  have h : contractTwo (fun y a => W y a) (coordTensor F p) z i =
      physicalOneCoord F H.T p z (eAxis i) :=
    chartPhysicalContraction_axes H.T F p z hz i
  rw [←h]
  unfold contractTwo
  exact Finset.sum_congr rfl (fun a _ =>
    congrArg (fun q : SpaceTimeModel => q a*coordTensor F p z a i) hV.symm)

theorem actualCorrectedTwist_chart_expansion
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M → ℝ) (p : M) (z : SpaceTimeModel) :
    let y := (extChartAt STModel p).symm z
    let F := physicalOneCoord H.F H.T p
    let G := physicalOneCoord (actualOrientedDual o H.g H.F) H.T p
    let L := physicalOneCoord (actualOrientedDual o H.g (actualExteriorOne (fun w => H.g w (H.T w)))) H.T p
    physicalOneCoord (actualCorrectedTwistTwo H o a b) H.T p z =
      L z-(2:ℝ) • ((a y) • G z-(b y) • F z) := by
  apply ContinuousLinearMap.ext
  intro u
  let y := (extChartAt STModel p).symm z
  let U := mfderiv STModel STModel (extChartAt STModel p).symm z u
  let f := H.F y (H.T y)
  let g := actualOrientedDual o H.g H.F y (H.T y)
  let l := actualOrientedDual o H.g (actualExteriorOne (fun w => H.g w (H.T w))) y (H.T y)
  change (l-(2:ℝ) • (a y • g-b y • f)) U = l U-(2:ℝ) • (a y • g U-b y • f U)
  simp only [sub_apply,smul_apply]

theorem actualCorrectedTwistPrimitive_near
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M → ℝ)
    (ha : ∀ y ∈ H.outside, HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y ∈ H.outside, HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (p : M) (hp : p ∈ H.outside) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ H.outside ∧
      ∃ f : M → ℝ, ∀ y ∈ U, HasMFDerivAt STModel RModel f y
        (actualCorrectedTwistTwo H o a b y (H.T y)) := by
  let K := actualExteriorOne (fun y => H.g y (H.T y))
  let G := actualOrientedDual o H.g H.F
  let L := actualOrientedDual o H.g K
  let C := actualCorrectedTwistTwo H o a b
  let e := extChartAt STModel p
  let z := e p
  let W := e.target ∩ e.symm ⁻¹' H.outside
  let A := physicalOneCoord C H.T p
  have hep : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hep
  have hW : IsOpen W :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) H.actualOutside_isOpen
  have hzW : z ∈ W := ⟨hz, by change e.symm (e p) ∈ H.outside; rwa [e.left_inv hep]⟩
  have hKj (x : SpaceTimeModel) (hx : x ∈ e.target) : MetricJetAt (coordTensor K p) x := by
    let W := writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)
    have h : MetricJetAt W x := actualOriginalKillingTwo_metricJet H p x hx
    intro i j
    have hg : (fun y => coordTensor K p y i j) =ᶠ[𝓝 x] fun y => W y i j := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
      exact actualKillingTwo_is_exteriorOne H p y hy i j
    exact (h i j).congr_of_eventuallyEq hg
  have hA : DifferentiableOn ℝ A W := by
    intro x hx
    have hLa := actualPhysicalOneCoord_differentiable_localJet H L p x hx.1
      (actualOrientedDual_of_actualJet H.actualOutside_isOpen o H.g K H.g_smooth
        H.lorentz p x hx.1 hx.2 (hKj x hx.1))
    have hGa := actualPhysicalOneCoord_differentiable_localJet H G p x hx.1
      (actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth H.F_smooth
        H.lorentz p x hx.1 hx.2)
    have hFa := actualPhysicalOneCoord_differentiable H H.F H.F_smooth p x hx.1
    have ha' := (actualOriginalPrimitive_chartDerivative H H.F a p x hx.1 (ha _ hx.2)).differentiableAt
    have hb' := (actualOriginalPrimitive_chartDerivative H G b p x hx.1 (hb _ hx.2)).differentiableAt
    have hAx : A = fun z => physicalOneCoord L H.T p z -
      (2:ℝ) • ((a (e.symm z)) • physicalOneCoord G H.T p z -
        (b (e.symm z)) • physicalOneCoord H.F H.T p z) :=
      funext (actualCorrectedTwist_chart_expansion H o a b p)
    rw [hAx]
    exact (hLa.sub ((differentiableAt_const (2:ℝ)).smul ((ha'.smul hGa).sub (hb'.smul hFa)))).differentiableWithinAt
  have hClosed (x : SpaceTimeModel) (hx : x ∈ W) (i j : Ix4) :
      chartPartial (fun y => A y (eAxis j)) x i = chartPartial (fun y => A y (eAxis i)) x j := by
    let V := fun y a => writtenGenerator H.flow p y a
    let R := fun y k => contractTwo V (coordTensor L p) y k -
      2*(a (e.symm y)*contractTwo V (coordTensor G p) y k-
        b (e.symm y)*contractTwo V (coordTensor H.F p) y k)
    have hh (k : Ix4) : (fun y => A y (eAxis k)) =ᶠ[𝓝 x] fun y => R y k := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx.1] with y hy
      dsimp only [A,C,R]
      rw [actualCorrectedTwist_chart_expansion H o a b p y]
      simp only [sub_apply,smul_apply,smul_eq_mul]
      rw [physicalOneCoord_actual_contract H L p y hy k,physicalOneCoord_actual_contract H G p y hy k,
        physicalOneCoord_actual_contract H H.F p y hy k]
    have hc (u k : Ix4) : chartPartial (fun y => A y (eAxis k)) x u =
      chartPartial (fun y => R y k) x u :=
      congrArg (fun D : SpaceTimeModel →L[ℝ] ℝ => D (eAxis u)) (hh k).fderiv_eq
    rw [hc i j,hc j i]
    apply sub_eq_zero.mp
    exact actualOriginalErnst_twist_closed_chart H o a b p x hx.1 hx.2 (ha _ hx.2) (hb _ hx.2) i j
  obtain ⟨r,hr,hsub,f,hf⟩ := trueChartPoincare_near A W hW hA hClosed z hzW
  refine ⟨e.source ∩ e ⁻¹' Metric.ball z r, ?_, ⟨hep,Metric.mem_ball_self hr⟩,?_,f ∘ e,?_⟩
  · exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  · intro y hy
    have hdy : e.symm (e y) ∈ H.outside := (hsub hy.2).2
    rwa [e.left_inv hy.1] at hdy
  · intro y hy
    exact actualPhysicalOneCoord_potential_readback H.T C p y hy.1 f (hf (e y) hy.2)

theorem actualGlobalErnstTwistPrimitive
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M → ℝ)
    (ha : ∀ y ∈ H.outside, HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y ∈ H.outside, HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y))) :
    let C := actualCorrectedTwistTwo H o a b
    ∃ f : M → ℝ, (∀ y ∈ H.outside, HasMFDerivAt STModel RModel f y (C y (H.T y))) ∧
      ∀ y ∈ H.outside, ∀ t : ℝ, f (H.flow.eval t y) = f y := by
  let C := actualCorrectedTwistTwo H o a b
  let _ : LocallyPathConnectedSpace H.outside := actualOutside_locallyPathConnected H
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  obtain ⟨p⟩ : Nonempty H.outside := inferInstance
  obtain ⟨f,hf⟩ := actualGlobalPrimitive_of_local H.outside H.actualOutside_isOpen p
    (fun x => C x (H.T x)) (actualCorrectedTwistPrimitive_near H o a b ha hb)
  exact ⟨f,hf,fun y hy t => originalPrimitive_stationary H C (actualCorrectedTwistTwo_alternating H o a b)
    H.outside H.outside_stationary f hf y hy t⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualCorrectedTwist_chart_expansion
#print axioms EMClassification.Tod4.actualCorrectedTwistPrimitive_near
#print axioms EMClassification.Tod4.actualGlobalErnstTwistPrimitive