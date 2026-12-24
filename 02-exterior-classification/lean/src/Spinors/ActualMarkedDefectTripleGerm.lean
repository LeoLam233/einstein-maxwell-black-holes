import integration_tod3.SpinActualMarkedFramedCoboundary

/-! The marked defect is a locally constant function on the *true*
triple chart overlap. An actual region lying in one reference chart
therefore has an explicit overlap coboundary from that very chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_native_spin_quaternion_product_continuousAt
    {X : Type*} [TopologicalSpace X] (Q P : X→NativeSpinQuaternion)
    (x : X) (q : ContinuousAt Q x) (p : ContinuousAt P x) :
    ContinuousAt (fun y=>nativeSpinQProduct (Q y) (P y)) x := by
  have q0 : ContinuousAt (fun y=>(Q y).1) x := continuous_fst.continuousAt.comp q
  have p0 : ContinuousAt (fun y=>(P y).1) x := continuous_fst.continuousAt.comp p
  have qv (i : Ix3) : ContinuousAt (fun y=>(Q y).2 i) x :=
    ((continuous_apply i).comp continuous_snd).continuousAt.comp q
  have pv (i : Ix3) : ContinuousAt (fun y=>(P y).2 i) x :=
    ((continuous_apply i).comp continuous_snd).continuousAt.comp p
  have bb : ContinuousAt (fun y=>dot (Q y).2 (P y).2) x :=
    (((qv 0).mul (pv 0)).add ((qv 1).mul (pv 1))).add ((qv 2).mul (pv 2))
  have cc (i : Ix3) : ContinuousAt (fun y=>cross3 (Q y).2 (P y).2 i) x := by
    fin_cases i
    · exact ((qv 1).mul (pv 2)).sub ((qv 2).mul (pv 1))
    · exact ((qv 2).mul (pv 0)).sub ((qv 0).mul (pv 2))
    · exact ((qv 0).mul (pv 1)).sub ((qv 1).mul (pv 0))
  have vv (i : Ix3) : ContinuousAt (fun y=>(nativeSpinQProduct (Q y) (P y)).2 i) x := by
    change ContinuousAt (fun y=>(Q y).1*(P y).2 i+(P y).1*(Q y).2 i-cross3 (Q y).2 (P y).2 i) x
    exact (((q0.mul (pv i)).add (p0.mul (qv i))).sub (cc i))
  exact ((q0.mul p0).sub bb).prodMk (continuousAt_pi.mpr vv)

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualC30RMarkedSpinPrelift.actual_prelift_continuousAt_written_chart
    (F : ActualC30RMarkedSpinPrelift A) {p q : M} {y : SpaceModel}
    (hy : y∈(A.spinOverlap p q : Set SpaceModel)) :
    ContinuousAt (fun z=>F.lift p q ((A.chart p).symm z)) y := by
  have m := (A.spinOverlap p q).isOpen.mem_nhds hy
  exact (((F.smoothScalar p q y hy).contDiffAt m).continuousAt).prodMk
    (continuousAt_pi.mpr (fun i=>((F.smoothVector p q i y hy).contDiffAt m).continuousAt))

theorem ActualC30RMarkedSpinPrelift.actual_defect_locally_constant_on_true_triple
    (F : ActualC30RMarkedSpinPrelift A)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    {p q r : M} {y : SpaceModel}
    (hy : y∈(A.spinOverlap p q : Set SpaceModel)) (hz : y∈(A.spinOverlap p r : Set SpaceModel)) :
    (fun w=>F.defect p q r ((A.chart p).symm w))=ᶠ[𝓝 y] fun _=>F.defect p q r ((A.chart p).symm y) := by
  let U := (A.spinOverlap p q : Set SpaceModel)∩(A.spinOverlap p r : Set SpaceModel)
  let z := fun w=>(A.chart p).symm w
  let T := A.transition p q
  let P := fun w=>F.lift p q (z w)
  let Q := fun w=>F.lift q r (z w)
  let R := fun w=>F.lift p r (z w)
  let B := fun w=>nativeSpinQProduct (Q w) (P w)
  have Uo : IsOpen U := (A.spinOverlap p q).isOpen.inter (A.spinOverlap p r).isOpen
  have yU : y∈U := ⟨hy,hz⟩
  have P₀ : ContinuousAt P y := F.actual_prelift_continuousAt_written_chart hy
  have R₀ : ContinuousAt R y := F.actual_prelift_continuousAt_written_chart hz
  have T0 : ContinuousAt T y :=
    ((diff p q y hy).contDiffAt ((A.spinOverlap p q).isOpen.mem_nhds hy)).continuousAt
  have into (w : SpaceModel) (h : w∈U) :
      T w∈(A.spinOverlap q r : Set SpaceModel) := by
    refine ⟨(A.chart q).map_source h.1.2,?_⟩
    change (A.chart q).symm (A.chart q (z w))∈(A.chart r).source
    rw [(A.chart q).left_inv h.1.2]
    exact h.2.2
  have Q₀ : ContinuousAt Q y := by
    have S := (F.actual_prelift_continuousAt_written_chart (into y yU)).comp T0
    apply S.congr
    filter_upwards [Uo.eventually_mem yU] with w hw
    change F.lift q r ((A.chart q).symm (A.chart q (z w)))=F.lift q r (z w)
    rw [(A.chart q).left_inv hw.1.2]
  have B₀ := actual_native_spin_quaternion_product_continuousAt Q P y Q₀ P₀
  apply actual_native_relative_spin_sign_locally_constant B R y
    (actual_quaternion_pair_continuous_at B R y B₀ R₀)
  filter_upwards [Uo.eventually_mem yU] with w hw
  have pS := (A.chart p).map_target hw.1.1
  have H := A.physical_spin_lift_defect_is_only_relative_sign pS hw.1.2 hw.2.2
    _ _ _ (F.actual_coframe_rank p _ ((A.chart p).map_source pS)) _ _ _
    (F.unit _ _ _ pS hw.1.2) (F.unit _ _ _ hw.1.2 hw.2.2) (F.unit _ _ _ pS hw.2.2)
    (F.physical _ _ _ pS hw.1.2) (F.physical _ _ _ hw.1.2 hw.2.2) (F.physical _ _ _ pS hw.2.2)
  exact ⟨H.1,F.unit _ _ _ pS hw.2.2,H.2.1⟩

theorem ActualC30RMarkedSpinPrelift.actual_reference_chart_trivializes_restricted_defect
    (F : ActualC30RMarkedSpinPrelift A) {anchor p q r x : M}
    (ha : x∈(A.chart anchor).source)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source) :
    let b := fun i j=>F.defect anchor i j x
    F.defect p q r x=b q r+b p q+b p r := by
  have H := F.defect_true_marked_cocycle ha hp hq hr
  let b := fun i j=>F.defect anchor i j x
  change b p q+b q r=F.defect p q r x+b p r at H
  have Z : b p r+b p r=0 := by
    rcases actual_mod_two_zero_or_one (b p r) with z|z <;> rw [z]
    · exact zero_add 0
    · decide
  change F.defect p q r x=b q r+b p q+b p r
  rw [add_comm (b q r) (b p q),H,add_assoc,Z,add_zero]

#print axioms actual_native_spin_quaternion_product_continuousAt
#print axioms ActualC30RMarkedSpinPrelift.actual_defect_locally_constant_on_true_triple
#print axioms ActualC30RMarkedSpinPrelift.actual_reference_chart_trivializes_restricted_defect
end
end EMClassification.Tod3.SpinClifford
