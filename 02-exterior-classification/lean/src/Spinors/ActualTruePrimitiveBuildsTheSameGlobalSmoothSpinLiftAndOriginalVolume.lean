import integration_tod3.SpinActualTrueCellularPrimitiveCorrectsIncreasingNativeChartTriplesAndReadsRepeatedDefects
import integration_tod3.SpinActualCorrectingEveryRepeatedAndReversedOverlapOfTheSamePhysicalPrelift
import integration_tod3.SpinActualReindexedPhysicalGoodCoverPreservesTheOriginalMetricVolumeAndSpinTransitions

/-! On the nerve of the physical charts, a cellular primitive corrects
the actual candidate spin transitions on every overlap, without
inventing lifts, ordered/repeated signs, a positive density, or a new
metric. The resulting globally smooth marked lift uses the original
coframes and the full original geometric volume. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function SpinClifford PairedGeometry Tod4 MeasureTheory
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_spin_the_original_cellular_primitive_produces_a_true_global_same_volume_marked_spin_structure
    {M J Face Edge:Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    [LinearOrder J] [Fintype Face] [DecidableEq Face] [DecidableEq Edge]
    {A:ActualSpatialMetricAtlas M} (P:ActualC30RMarkedSpinPrelift A) (p:J→M) (sel:M→J) (cover:∀x,x∈(A.chart (p (sel x))).source)
    (smooth:∀a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (one:∀a,IsPreconnected (A.chart (p a)).source)
    (two:∀a b,IsPreconnected ((A.chart (p a)).source∩(A.chart (p b)).source))
    (tri:Face→Fin 3→M) (point:Face→M) (edge:J→J→Edge)
    (d₂:(Face→ZMod 2)→ₗ[ZMod 2](Edge→ZMod 2))
    (registration:∀i j k x,i < j→j < k→x∈(A.chart (p i)).source→x∈(A.chart (p j)).source→x∈(A.chart (p k)).source→
      ∃(f:Face) (V:Set M),tri f=![p i,p j,p k] ∧ IsPreconnected V ∧ x∈V ∧ point f∈V ∧
        (∀y∈V,y∈(A.chart (p i)).source∧y∈(A.chart (p j)).source∧y∈(A.chart (p k)).source) ∧
        d₂ (Pi.single f 1)=Pi.single (edge i j) 1+Pi.single (edge j k) 1+Pi.single (edge i k) 1)
    (primitive:∃β:(Edge→ZMod 2)→ₗ[ZMod 2]ZMod 2,
      β.comp d₂=actualSpinFaceChargeLinear (fun f=>P.defect (tri f 0) (tri f 1) (tri f 2) (point f))) :
    let B:=A.actualSelectPhysicalCover p sel cover
    ∃(G:ActualC30RMarkedSpinLift B) (b:J→J→ZMod 2),B.volume=A.volume ∧
      (∀x,G.coframe x=P.coframe (p (sel x))) ∧
      ∀x y v,G.lift x y v=actualSpinLiftSign (b (sel x) (sel y)) (P.lift (p (sel x)) (p (sel y)) v) := by
  intro B
  obtain ⟨β,pr⟩:=primitive
  let s:=fun a b=>β (Pi.single (edge a b) 1)
  have inc:=actual_spin_original_cellular_coboundary_controls_each_true_increasing_triple P p smooth tri point edge d₂ registration β pr
  obtain ⟨single,back,e₁,e₂⟩:=actual_spin_single_and_pair_signs_come_from_the_same_physical_prelift P p smooth one two
  let b:=actualSpinCorrectingSignsInAllOrders s single back
  have real:=actual_spin_original_face_primitive_and_physical_repeated_overlap_signs_correct_all_orders P p s single back
    e₁ (fun i j x _=>e₂ i j x) inc
  obtain ⟨G,frame,lift⟩:=actual_spin_corrected_physical_label_cover_gives_one_original_marked_spin_lift P p sel cover b real
  exact ⟨G,b,A.actual_selected_label_cover_preserves_the_full_original_physical_volume p sel cover,frame,lift⟩

#print axioms actual_spin_the_original_cellular_primitive_produces_a_true_global_same_volume_marked_spin_structure
end
end EMClassification.Tod3.SpinObstruction
