import integration_tod3.SpinActualPreliftFromTrueOverlaps
import integration_tod3.SpinActualBranchCoverLifting

/-! The actual obstruction of any prelift on a physical region
with a true spin framing is the coboundary of its relative overlap
signs. This is the exact restriction identity used on the spherical
boundary components, not a separate vanishing hypothesis on their
true mod-two cycles. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actual_marked_relative_overlap_sign
    (F : ActualC30RMarkedSpinPrelift A) (G : ActualC30RMarkedSpinLift A) (p q x : M) : ZMod 2 :=
  actualNativeRelativeSpinSign (F.lift p q x) (G.lift p q x)

theorem actual_marked_lifts_same_real_rotation
    (F : ActualC30RMarkedSpinPrelift A) (G : ActualC30RMarkedSpinLift A)
    (same : F.coframe=G.coframe) {p q x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    nativeSpinQMatrix (F.lift p q x)=nativeSpinQMatrix (G.lift p q x) := by
  let P := F.coframe p (A.chart p x)
  have H := G.physical p q x hp hq
  rw [←same] at H
  have E := (F.physical p q x hp hq).symm.trans H
  have P0 : IsUnit P.det := F.actual_coframe_rank p _ ((A.chart p).map_source hp)
  have D := congrArg (fun T : SpinRealMatrix=>T*P⁻¹) E
  change (nativeSpinQMatrix (F.lift p q x)*P)*P⁻¹=(nativeSpinQMatrix (G.lift p q x)*P)*P⁻¹ at D
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ P0,Matrix.mul_one] using D

theorem actual_marked_relative_sign_reads_product
    (F : ActualC30RMarkedSpinPrelift A) (G : ActualC30RMarkedSpinLift A)
    (same : F.coframe=G.coframe) {p q x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    actualSpinLiftSign (actual_marked_relative_overlap_sign F G p q x) (G.lift p q x)=F.lift p q x :=
  (actual_native_relative_spin_sign_reads _ _ (F.unit p q x hp hq) (G.unit p q x hp hq)
    (actual_marked_lifts_same_real_rotation F G same hp hq)).2

theorem actual_marked_obstruction_vanishes_on_physically_framed_region
    (F : ActualC30RMarkedSpinPrelift A) (G : ActualC30RMarkedSpinLift A)
    (same : F.coframe=G.coframe) {p q r x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source) :
    let c := actual_marked_relative_overlap_sign F G
    F.defect p q r x=c q r x+c p q x+c p r x := by
  let c := actual_marked_relative_overlap_sign F G
  have A₀ := actual_marked_relative_sign_reads_product F G same hp hq
  have B₀ := actual_marked_relative_sign_reads_product F G same hq hr
  have C₀ := actual_marked_relative_sign_reads_product F G same hp hr
  have H := (F.defect_reads_physical_product hp hq hr)
  rw [←A₀,←B₀,←C₀,actual_spin_lift_sign_product,actual_spin_lift_sign_add,G.cocycle p q r x hp hq hr] at H
  have E := actual_spin_lift_sign_injective (G.lift p r x) (G.unit p r x hp hr) H
  change F.defect p q r x+c p r x=c q r x+c p q x at E
  have N : c p r x+c p r x=0 := by
    rcases actual_mod_two_zero_or_one (c p r x) with h|h <;> rw [h]
    · exact zero_add 0
    · decide
  change F.defect p q r x=c q r x+c p q x+c p r x
  rw [←E,add_assoc,N,add_zero]

theorem actual_marked_relative_sign_locally_constant_in_real_overlap
    (F : ActualC30RMarkedSpinPrelift A) (G : ActualC30RMarkedSpinLift A) (same : F.coframe=G.coframe)
    {p q : M} {y : SpaceModel} (hy : y∈(A.spinOverlap p q : Set SpaceModel)) :
    (fun z=>actual_marked_relative_overlap_sign F G p q ((A.chart p).symm z))=ᶠ[𝓝 y]
      fun _=>actual_marked_relative_overlap_sign F G p q ((A.chart p).symm y) := by
  let f := fun z=>F.lift p q ((A.chart p).symm z)
  let g := fun z=>G.lift p q ((A.chart p).symm z)
  have m := (A.spinOverlap p q).isOpen.mem_nhds hy
  have fC : ContinuousAt f y :=
    (((F.smoothScalar p q y hy).contDiffAt m).continuousAt).prodMk
      (continuousAt_pi.mpr (fun i=>((F.smoothVector p q i y hy).contDiffAt m).continuousAt))
  have gC : ContinuousAt g y :=
    (((G.smoothScalar p q y hy).contDiffAt m).continuousAt).prodMk
      (continuousAt_pi.mpr (fun i=>((G.smoothVector p q i y hy).contDiffAt m).continuousAt))
  apply actual_native_relative_spin_sign_locally_constant f g y
    (actual_quaternion_pair_continuous_at f g y fC gC)
  filter_upwards [(A.spinOverlap p q).isOpen.eventually_mem hy] with z hz
  have hzP := (A.chart p).map_target hz.1
  exact ⟨F.unit _ _ _ hzP hz.2,G.unit _ _ _ hzP hz.2,
    actual_marked_lifts_same_real_rotation F G same hzP hz.2⟩

#print axioms actual_marked_obstruction_vanishes_on_physically_framed_region
#print axioms actual_marked_relative_sign_locally_constant_in_real_overlap
end
end EMClassification.Tod3.SpinClifford
