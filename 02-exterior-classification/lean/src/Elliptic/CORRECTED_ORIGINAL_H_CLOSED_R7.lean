import TOD4_ORIGINAL_KOMAR_SIGNED_R3
import TOD4_ACTUAL_WEDGE_RICCI_R8
import TOD4_ORIGINAL_PRIMITIVE_CHART_READ_R2
import TOD4_DUAL_OF_CHART_JET
import TOD4_ORIGINAL_KILLING_CLOSED_R3

/-! C30R (closed): both actual real slots of H=K_c−2 conjugate(Φ)F_c
are closed on the same original exterior, with precisely the selected
orientation. The input potentials are the actual Maxwell primitives. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.StationaryTransform
open scoped Manifold Topology BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1700000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualComplexMaxwellWedge_re
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm x ∈ H.outside) (i j k : Ix4) :
    let T := writtenGenerator H.flow p
    let F := coordTensor H.F p x
    let G := coordTensor (actualOrientedDual o H.g H.F) p x
    (complexOriginalWedge (fun a => T x a) F G i j k).re = 0 := by
  let F := coordTensor H.F p x
  let G := coordTensor (actualOrientedDual o H.g H.F) p x
  let T := writtenGenerator H.flow p
  let P := complexOriginalTwo F G
  let s := o.sign p x
  have hF : ∀ a b, F a b = -F b a := coordTensor_skew H.F H.F_alt p x
  have hG : ∀ a b, G a b = -G b a :=
    coordTensor_skew (actualOrientedDual o H.g H.F) (actualOrientedDual_isAlternating o H.g H.F) p x
  have hP : skew P := by
    intro a b
    change (F a b : ℂ)+Complex.I*(G a b : ℂ) = -((F b a : ℂ)+Complex.I*(G b a : ℂ))
    rw [hF a b,hG a b]
    push_cast
    ring
  have hPc : skew (fun a b => star (P a b)) := by
    intro a b
    change star (P a b) = -star (P b a)
    rw [hP a b,star_neg]
  have hDual : physicalPointDual (coordTensor H.g p x) F s = G := by
    ext a b
    rw [physicalPointDual_eq_coord]
    exact (actualOrientedDual_chart_receipt o H.g H.F H.lorentz p x hx hd a b).symm
  obtain ⟨J,hJ,hMet⟩ := actualWrittenLorentz_frame H.g H.lorentz p hx
  have hOrtho : wedge22 (fun a b => star (P a b)) P = 0 :=
    physicalOppositeWedge_from_frame _ F G F G J s (o.sign_unit p x hx hd) hJ hMet hF hF hDual hDual
  exact actualMaxwellWedge_re_zero_of_opposite (fun a => T x a) P hP hPc hOrtho i j k

theorem actualOriginalCorrectedKilling_closed
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M → ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (hd : (extChartAt STModel p).symm x ∈ H.outside)
    (ha : HasMFDerivAt STModel RModel a ((extChartAt STModel p).symm x)
      (H.F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x))))
    (hb : HasMFDerivAt STModel RModel b ((extChartAt STModel p).symm x)
      (actualOrientedDual o H.g H.F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x))))
    (i j k : Ix4) :
    let A := a ∘ (extChartAt STModel p).symm
    let B := b ∘ (extChartAt STModel p).symm
    let K := writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)
    let L := coordTensor (actualOrientedDual o H.g (actualExteriorOne (fun y => H.g y (H.T y)))) p
    let F := coordTensor H.F p
    let G := coordTensor (actualOrientedDual o H.g H.F) p
    exteriorDerivative (correctedByTwo K (scalarCov2 A F) (scalarCov2 B G)) x i j k = 0 ∧
      exteriorDerivative (correctedByTwo L (scalarCov2 A G) (scalarCov2 (fun y => -B y) F))
        x i j k = 0 := by
  let e := extChartAt STModel p
  let A := a ∘ e.symm
  let B := b ∘ e.symm
  let g := coordTensor H.g p
  let V := writtenGenerator H.flow p
  let K := writtenKillingTwo g V
  let Kactual := actualExteriorOne (fun y => H.g y (H.T y))
  let L := coordTensor (actualOrientedDual o H.g Kactual) p
  let F := coordTensor H.F p
  let Gdual := actualOrientedDual o H.g H.F
  let G := coordTensor Gdual p
  let s := o.sign p x
  let Rstar := fun a b c : Ix4 => s * komarStarRicci g V x a b c
  have hK : MetricJetAt K x := actualOriginalKillingTwo_metricJet H p x hx
  have hKactual : MetricJetAt (coordTensor Kactual p) x := by
    intro i j
    have hk : (fun y => coordTensor Kactual p y i j) =ᶠ[𝓝 x] fun y => K y i j := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
      exact actualKillingTwo_is_exteriorOne H p y hy i j
    exact (hK i j).congr_of_eventuallyEq hk
  have hL : MetricJetAt L x :=
    actualOrientedDual_of_actualJet H.actualOutside_isOpen o H.g Kactual H.g_smooth H.lorentz p x hx hd hKactual
  have hL0 : exteriorDerivative L x i j k = 2 * Rstar i j k := by
    rw [actualOriginalKomar_signed_chart H o p x hx hd i j k]
    unfold Rstar s
    ring
  have hF : MetricJetAt F x := actualMetricJetAt H.F H.F_smooth p x hx
  have hG : MetricJetAt G x :=
    actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth H.F_smooth H.lorentz p x hx hd
  have hF0 : exteriorDerivative F x i j k = 0 := (H.equations p x hx).2.1 i j k
  have hG0 : exteriorDerivative G x i j k = 0 :=
    actualDual_closed H.actualOutside_isOpen H.g H.F Gdual H.equations
      (actualOrientedDual_on o H.g H.F H.lorentz) p x hx hd i j k
  have hAc (m : Ix4) : chartPartial A x m = realPointContraction (fun a => V x a) (F x) m :=
    actualOriginalPrimitive_chart_contraction H H.F a p x hx ha m
  have hBc (m : Ix4) : chartPartial B x m = realPointContraction (fun a => V x a) (G x) m :=
    actualOriginalPrimitive_chart_contraction H Gdual b p x hx hb m
  have hParts := actualMaxwellWedge_parts (fun a => V x a) (F x) (G x) i j k
  have hr : oneTwoWedge (scalarGradient A) F x i j k +
      oneTwoWedge (scalarGradient B) G x i j k = 0 := by
    rw [actualComplexMaxwellWedge_re H o p x hx hd i j k] at hParts
    simpa only [oneTwoWedge,scalarGradient,hAc,hBc,realPointWedge] using hParts.1.symm
  have hi : oneTwoWedge (scalarGradient A) G x i j k -
      oneTwoWedge (scalarGradient B) F x i j k = Rstar i j k := by
    have h := actualOriginalMaxwellWedge_reads_Ricci H o p x hx hd i j k
    change (complexOriginalWedge (fun a => V x a) (F x) (G x) i j k).im = Rstar i j k at h
    rw [hParts.2] at h
    simpa only [oneTwoWedge,scalarGradient,hAc,hBc,realPointWedge] using h
  exact correctedKillingFields_closed K L F G A B x Rstar
    (actualOriginalPrimitive_chartDerivative H H.F a p x hx ha).differentiableAt
    (actualOriginalPrimitive_chartDerivative H Gdual b p x hx hb).differentiableAt
    hK hL hF hG i j k (originalWrittenKillingTwo_closed H p x hx i j k) hL0 hF0 hG0 hr hi

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualComplexMaxwellWedge_re
#print axioms EMClassification.Tod4.actualOriginalCorrectedKilling_closed
