import integration_tod3.SpinActualRestrictedPhysicalLift
import integration_tod3.PairedFluxActualPhysicalCutoffCovariance
import integration_tod3.SpinActualSpatialCollarFaceOverlap
import integration_tod3.SpinActualNativeMetricLocalExtension
import integration_tod3.SpinActualEveryTrueInteriorChartOfTheUnreflectedHalfComputesWeakSwitchedStokesFromItsOwnTwoSmoothBranchesAndTheActualPhysicalVolume

/-! On the genuine open original half, one coherent switched field supplies
every interior Stokes window on the ambient physical atlas. The scalar reads
the very same density, and the current is pushed by the original Fréchet
derivative, not by a replacement frame or reflection law. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M : Type*} [TopologicalSpace M]

theorem actual_native_marked_coframe_pays_true_spatial_quadratic
    {A : ActualSpatialMetricAtlas M} (F : ActualC30RMarkedSpinLift A)
    (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) (v : Tangent) (hv : v≠0) :
    0<spinPhysicalQuadratic (A.metric p y) v := by
  let T := F.coframe p y
  have read : T.transpose*T=A.metric p y := F.coframeMetric p y hy
  have h : IsUnit T.det := by
    apply isUnit_iff_ne_zero.mpr
    intro bad
    have pos := A.metricPositive p y hy
    rw [←read,Matrix.det_mul,Matrix.det_transpose,bad,mul_zero] at pos
    exact lt_irrefl _ pos
  rw [←read]
  simpa only [Matrix.mul_one] using
    (actual_spatial_metric_pull_positive (1:SpinRealMatrix) T h actual_spin_identity_quadratic_pos v hv)

def actual_original_one_coherent_written_field_builds_an_interior_window
    (A : ActualSpatialMetricAtlas M) (F : ActualC30RMarkedSpinLift A)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (W : ActualWrittenSwitchedField (A.restrictOpen U Uo))
    (d : M→ℝ) (j : M→SpaceModel)
    (hd : ∀ x : U,d x.val=W.readIntrinsic x)
    (hj : ∀ (x : U) i,(j x.val) i=actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x)
      ((A.restrictOpen U Uo).chart x x) i)
    (p : M) (hp : p∈U) : ActualOriginalInteriorSwitchWindow A d j p := by
  let C := A.restrictOpen U Uo
  let P : U := ⟨p,hp⟩
  have source (q : U) : (C.chart q).source=Subtype.val ⁻¹' (A.chart q.val).source :=
    A.restrictOpenChart_source U Uo q
  have target : (C.chart P).target=A.halfWrittenTarget U p :=
    A.restrictOpenChart_target U Uo P
  have reads (q x : U) : C.chart q x=A.chart q.val x.val :=
    A.restrictOpenChart_apply U Uo q x
  refine {
    patch := U ∩ (A.chart p).source
    center := ⟨hp,A.memSource p⟩
    openPatch := Uo.inter (A.chart p).open_source
    source := inter_subset_right
    window := (C.chart P).target
    openWindow := (C.chart P).open_target
    target := ?_
    image := ?_
    a := W.left P
    b := W.right P
    E := W.E P
    J := W.J P
    asmooth := W.smoothLeft P
    bsmooth := W.smoothRight P
    esmooth := W.smoothE P
    jsmooth := W.smoothJ P
    sym := ?_
    pos := ?_
    divergence := ?_
    current := ?_ }
  · rw [target]
    exact inter_subset_left
  · intro x hx
    let X : U := ⟨x,hx.1⟩
    have xs : X∈(C.chart P).source := by rw [source]; exact hx.2
    rw [←reads P X]
    exact (C.chart P).map_source xs
  · intro y hy i k
    have eq := congrFun (congrFun (W.symMetric P y hy).symm i) k
    change A.metric p y i k=A.metric p y k i at eq
    exact eq
  · intro y hy v hv
    apply actual_native_marked_coframe_pays_true_spatial_quadratic F p y _ v hv
    rw [target] at hy
    exact hy.1
  · intro x hx
    let X : U := ⟨x,hx.1⟩
    have xP : X∈(C.chart P).source := by rw [source]; exact hx.2
    have eq := W.actual_same_intrinsic_scalar X P X ⟨C.memSource X,xP⟩
    rw [hd X]
    change _=actualNativeSwitchIntrinsicDensity (C.metric P) (W.left P) (W.right P) (W.E P) (W.J P)
      (A.chart p x)
    rw [←reads P X]
    exact eq
  · intro x hx i
    let X : U := ⟨x,hx.1⟩
    let y := C.chart X X
    let J := actualSpatialJacobian (C.transition X P) y
    let V := actualNativeSwitchVector (W.left P) (W.right P) (W.E P) (W.J P)
    have xP : X∈(C.chart P).source := by rw [source]; exact hx.2
    have yt : y∈(C.chart X).target := (C.chart X).map_source (C.memSource X)
    have inv : IsUnit J.det := by
      apply isUnit_iff_ne_zero.mpr
      intro bad
      have g := C.metricTransition X P X ⟨C.memSource X,xP⟩
      change C.metric X y=J.transpose*C.metric P (C.transition X P y)*J at g
      have pd := C.metricPositive X y yt
      rw [g,Matrix.det_mul,bad,mul_zero] at pd
      exact lt_irrefl _ pd
    have pv : (fun k=>j x k)=J⁻¹.mulVec (V (C.transition X P y)) := by
      exact (funext (hj X)).trans (W.actual_vector_read_coherent X P X ⟨C.memSource X,xP⟩)
    have push : J.mulVec (fun k=>j x k)=V (C.transition X P y) := by
      rw [pv,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ inv,Matrix.one_mulVec]
    have germ : C.transition X P=ᶠ[𝓝 y] A.transition x p :=
      A.restrictOpen_transition_germ U Uo X P y yt
    have lift := actual_spatial_transfer_vector (fderiv ℝ (C.transition X P) y) (j x)
    change J.mulVec (fun k=>j x k)=(fun k=>(fderiv ℝ (C.transition X P) y (j x)) k) at lift
    have eq := congrFun (lift.symm.trans push) i
    have dest : C.transition X P y=A.chart p x :=
      (C.transition_reads (q:=P) (C.memSource X)).trans (reads P X)
    have yread : y=A.chart x x := reads X X
    rw [germ.fderiv_eq,dest,yread] at eq
    exact eq

#print axioms actual_native_marked_coframe_pays_true_spatial_quadratic
#print axioms actual_original_one_coherent_written_field_builds_an_interior_window
end
end EMClassification.Tod3.SwitchedFlux
