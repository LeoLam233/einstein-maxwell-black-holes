import integration_tod3.RecoveryActualOriginalStationaryClockAndLapseJetsForRankOneInverse

/-! The original rank-one inverse for the metric and pure electric member
produces exact model tensor values on every original physical tangent.
The derivative from N⁻¹=V(Y) is computed on M. Neither of the two
published tensor matches is used as a premise. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic MPCenters ConverseGlue SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryOriginalStaticRankOnePair (H:ClassificationInput (M:=M) (S:=S)) {V:Set SpaceTimeModel}
    (α:ℝ) (C:ChartDiffeo H.outside V) (N:M→ℝ) (E:MetricField M) (x:M) : Prop :=
  let T:=α • H.T x
  let dt:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (fun w=>C.toFun w 0) x
  let dY:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualSingleCoulombSpatialProjection ∘ C.toFun) x
  let dN:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel N x
  let B:=rankOneInv T ((1-mpScale (N x)) • dt.toLinearMap)
  ∀v w:TVec x,H.g x v w=(mpScale (N x))⁻¹*
    (-(N x)^2*dt (B v)*dt (B w)+((N x)⁻¹)^2*(∑i:Ix3,(dY (B v)) i*(dY (B w)) i)) ∧
    E x v w=dN (B v)*dt (B w)-dN (B w)*dt (B v)

theorem actual_recovery_original_rank_one_pair_gives_both_published_pure_tensors
    (H:ClassificationInput (M:=M) (S:=S)) {k:ℕ} (P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P))
    (α:ℝ) (ap:0<α) (line:∀x∈H.outside,∀t,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0)
    (N:M→ℝ) (np:∀x∈H.outside,0<N x)
    (nv:∀x∈H.outside,(N x)⁻¹=P.mpActualSameEuclideanHarmonicDeviation (actualSingleCoulombSpatialProjection (C.toFun x)))
    (E:MetricField M) (old:∀x∈H.outside,actualRecoveryOriginalStaticRankOnePair H α C N E x) :
    ∀x∈H.outside,∀a b:TVec x,let z:=C.toFun x;let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel C.toFun x
      H.g x a b=matrixBilinear (MPmatrix P false z) (J a) (J b) ∧ E x a b=matrixBilinear (MPmatrix P true z) (J a) (J b) := by
  intro x hx a b z J
  let T:=α • H.T x
  let Y:=actualSingleCoulombSpatialProjection ∘ C.toFun
  let V:=P.mpActualSameEuclideanHarmonicDeviation
  let dt:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (fun w=>C.toFun w 0) x
  let dY:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel Y x
  let dN:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel N x
  let q:=fun z:SpaceTimeModel=>(1+V (actualSingleCoulombSpatialProjection z))⁻¹
  let dQ:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (q ∘ C.toFun) x
  let B:=rankOneInv T ((1-mpScale (N x)) • dt.toLinearMap)
  let dy:=fun i:Ix3=>((PiLp.proj 2 (fun _:Ix3=>ℝ) i).comp dY).toLinearMap
  obtain ⟨_,tT,yT,nT,fd⟩:=actual_recovery_original_same_static_lapse_and_clock_jet H P C α ap line N np nv x hx
  have sT (i:Ix3) : dy i T=0 := by change (dY T) i=0;rw [show dY T=0 from yT];rfl
  have gE:=actual_MP_original_metric_full_static_inverse T dt.toLinearMap dy tT sT (N x) (np x hx)
    (fun v w=>H.g x v w) (fun v w=>(old x hx v w).1) a b
  have E0:E x a b=dQ a*dt b-dQ b*dt a:=by
    have ele:=actual_MP_two_form_inverse T dt.toLinearMap dN.toLinearMap tT nT (N x) a b
    have eb: E x a b=dN (B a)*dt (B b)-dN (B b)*dt (B a):=(old x hx a b).2
    change dN (B a)*dt (B b)-dN (B b)*dt (B a)=mpScale (N x)*(dN a*dt b-dN b*dt a) at ele
    rw [eb,ele,show dQ a=mpScale (N x)*dN a from fd a,show dQ b=mpScale (N x)*dN b from fd b]
    ring
  obtain ⟨qS,g,f,_⟩:=actual_recovery_published_MP_tensors_read_one_genuine_punctured_scalar P z (C.mapsTo hx)
  obtain ⟨tj,yj⟩:=actual_recovery_genuine_chart_native_clock_and_space_differentials H C x hx
  have time (v:TVec x) : dt v=(J v) 0 := tj v
  have spatial (i:Ix3) (v:TVec x) : dy i v=(J v) i.succ :=
    congrArg (fun y:SpaceModel=>y i) (yj v)
  have cs:=((C.smooth x hx).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have qs:MDifferentiableAt STModel RModel q z:=(contMDiffAt_iff_contDiffAt.mpr qS).mdifferentiableAt (by simp)
  have qj (v:TVec x) : dQ v=fderiv ℝ q z (J v) := by
    change mfderiv STModel RModel (q ∘ C.toFun) x v=_
    rw [mfderiv_comp x qs cs,mfderiv_eq_fderiv]
    rfl
  constructor
  · rw [g (J a) (J b)]
    change H.g x a b= -((1+V (Y x))^2)⁻¹*(J a) 0*(J b) 0+(1+V (Y x))^2*_
    change H.g x a b= -(1+(N x)⁻¹)⁻¹^2*dt a*dt b+(1+(N x)⁻¹)^2*(∑i:Ix3,dy i a*dy i b) at gE
    simp only [time,spatial] at gE
    rw [←show (N x)⁻¹=V (Y x) from nv x hx,←inv_pow]
    exact gE
  · rw [f (J a) (J b),E0,qj,qj,time,time]

#print axioms actual_recovery_original_rank_one_pair_gives_both_published_pure_tensors
end
end EMClassification.Tod3.Recovery