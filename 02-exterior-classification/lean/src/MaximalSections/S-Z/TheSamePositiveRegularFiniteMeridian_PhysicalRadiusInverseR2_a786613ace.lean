import C30RTod5TheOriginalPositiveFiniteSectionItselfBuildsItsOwnRegularRadiusInverseAndHeightInTheSameSignedPhysicalMetricR2
import C30RTod5TheSameTrueOldRegularPositiveHalfGraphPaysTheFullNativeWeakMaximalLawDirectlyFromTheAlreadySolvedPhysicalSection

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "P" => (ℝ×A)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

def c30rTod5ActualRegularOldFiniteSpatialSlots : V→L[ℝ]P :=
  (PiLp.proj 2 (fun _:Ix3=>ℝ) 0).prod
    ((PiLp.proj 2 (fun _:Ix3=>ℝ) 1).prod (PiLp.proj 2 (fun _:Ix3=>ℝ) 2))

/-- The meridian inverse does not merely match the regular height:
every point of that regular positive graph is the same original
stationary event of the uncut old section. The old orbit point is
the exact original one evaluated on the inverse radius and the
same physical label. -/
theorem c30rTod5_the_same_regular_meridians_actual_radius_inverse_keeps_the_original_graph_event_in_every_true_positive_receiver
    (N:RestActualOriginalPhysicalEndReceipt H τ)(X:E→M)(q:P→C30RBase H)(u:C30RBase H→ℝ)
    (t r w:P→ℝ)(O:Set A)(d:ℝ):
    let C:=c30rTod5CanonicalTravelSlots
    let Z:Set P:=Ioo (0:ℝ) d×ˢO
    let U:Set P:=Ioo (0:ℝ) (d/2)×ˢO
    let W:=c30rTod5ActualRegularOldFiniteSpatialSlots
    let h:=w∘W
    let j:=actualGraphTiltedRepackImmersion h
    (∀a∈Z,
      X (C.symm (a.1*Real.sinh (t a),a.1*Real.cosh (t a),a.2))=
        (N.product (u (q a),q a)).val) →
    (∀p∈U,(r p,p.2)∈Z ∧ r p*Real.cosh (t (r p,p.2))=p.1 ∧
      w p=r p*Real.sinh (t (r p,p.2))) →
    ∀x:V,W x∈U→
      let p:=W x
      X (j x)=(N.product (u (q (r p,p.2)),q (r p,p.2))).val:=by
  intro C Z U W h j old inv x hx p
  obtain ⟨rr,c,s⟩:=inv p hx
  have cw:C (j x)=(w p,p.1,p.2):=by
    change C (actualAxisRepack.symm (w p,x))=(w p,p.1,p.2)
    rfl
  have eq:j x=C.symm (r p*Real.sinh (t (r p,p.2)),r p*Real.cosh (t (r p,p.2)),p.2):=by
    apply C.injective
    rw [cw,C.apply_symm_apply,←c,←s]
  rw [eq]
  exact old (r p,p.2) rr

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_regular_meridians_actual_radius_inverse_keeps_the_original_graph_event_in_every_true_positive_receiver
