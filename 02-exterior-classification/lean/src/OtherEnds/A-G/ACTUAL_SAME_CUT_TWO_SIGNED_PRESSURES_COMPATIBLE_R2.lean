import TOD6_OTHER_END_ACTUAL_WRITTEN_PRESSURE_SAME_METRIC_UNIT_VECTOR_R2
import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_CORNER_SWITCHED_PRESSURE_R4

open Set Filter Function Matrix
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def OriginalKIDEndContext.otherEndNativeRealRaisedField
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) (x : SpaceModel) : SpaceModel :=
  WithLp.toLp 2 (fun i : Ix3 => otherEndNativeRaisedTimeRow s dual i
    (Q.actualOtherEndNativeFrameMetric x,Q.actualOtherEndNativeKillingSkewMatrix x))

/-- The two actual signed written pressures agree on the original
chosen corner itself. This deliberately does not make the two
inward normal vectors equal at a genuine corner. -/
theorem OriginalKIDEndContext.other_end_actual_same_cut_signed_pair_pressure_compatibility
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x v w : SpaceModel)
    (f g : SpaceModel → ℝ) (s a b c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hh : IsUnit (Q.endMetric x).det) (hSym : ∀ i j, Q.endMetric x i j = Q.endMetric x j i)
    (hBlock : Q.actualOtherEndNativeFrameMetric x = otherEndNormalCutBlock (Q.endMetric x))
    (hV : endMatrixPair (Q.endMetric x) (-v) (-v) = 1)
    (hW : endMatrixPair (Q.endMetric x) w w = 1)
    (hf : ∀ u, fderiv ℝ f x u = c * endMatrixPair (Q.endMetric x) u (-v))
    (hg : ∀ u, fderiv ℝ g x u = d * endMatrixPair (Q.endMetric x) u w) :
    let G := Q.actualOtherEndNativeFrameMetric x
    let L := Q.actualOtherEndNativeKillingSkewMatrix x
    let Lstar := physicalPointDual G L s
    let k : Ix4 → ℝ := Fin.cases 1 (fun i => v i)
    let m : Ix4 → ℝ := Fin.cases 1 (fun i => w i)
    (∀ j, ∑ i, k i*L i j = a*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, m i*L i j = (-a)*(∑ i, m i*G i j)) →
    (∀ j, ∑ i, k i*Lstar i j = b*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, m i*Lstar i j = (-b)*(∑ i, m i*G i j)) →
    ∀ dual : Bool,
      let U := Q.otherEndNativeRealRaisedField s dual
      let I := fun y => (Q.endMetric y)⁻¹
      otherEndWrittenInwardPairing I f U x = otherEndWrittenInwardPairing I g U x := by
  intro G L Lstar k m h1 h2 h3 h4 dual U I
  have eq := Q.other_end_actual_corner_both_native_pressure_switches_agree x s a b
    (fun i => v i) (fun i => w i) hBlock hh hSym h1 h2 h3 h4 dual
  rw [other_end_actual_written_pressure_reads_same_metric_unit_vector (Q.endMetric x) I f U x (-v)
    c hc hh rfl hf hV,
    other_end_actual_written_pressure_reads_same_metric_unit_vector (Q.endMetric x) I g U x w
    d hd hh rfl hg hW]
  unfold endMatrixPair
  have hSort (u : SpaceModel) :
      (∑ i : Ix3, ∑ j : Ix3, Q.endMetric x i j * U x i * u j) =
      ∑ i : Ix3, ∑ j : Ix3, U x i * u j * Q.endMetric x i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hSort,hSort]
  exact eq

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_cut_signed_pair_pressure_compatibility