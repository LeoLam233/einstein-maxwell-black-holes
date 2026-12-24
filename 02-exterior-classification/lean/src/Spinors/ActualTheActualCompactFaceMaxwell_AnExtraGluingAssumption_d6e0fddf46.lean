import integration_tod3.SpinActualTheRealOriginalSideFieldWithTangentZAndEqualTracesOfOneSpinorHasLinearVanishingNormalFluxAtEveryCompactDoubleSeam
import integration_tod3.SpinActualTheTwoGenuineOrdersOfTheCompactFoldedMaxwellCurrentVanishOnEveryPhysicalEndWithoutAnyMaxwellReflectionLaw
import integration_tod3.SpinActualOuterGraphShiftFrame
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem actual_spin_the_genuine_compact_face_Maxwell_normal_components_and_vanishing_lapse_give_the_true_tangent_Z_and_zero_threshold
    (S:ActualPairSlot) (X ν:V3) (nl:S.n=0)
    (fields:∃e b m:ℝ,S.E₁=e • ν ∧ S.B₁=b • ν ∧ S.magnetic=m • ν):
    S.t=0 ∧ ∃c:ℝ,S.c=c • ν ∧ dot3 ν (cross3 X S.c)=0:=by
  obtain ⟨e,b,m,E,B,G⟩:=fields
  let c:ℝ:=(m+S.a*b-S.j*e)/S.m
  have eq:S.c=c • ν:=by
    ext i
    have h:=congrFun S.B_exact i
    rw [G,E,B] at h
    simp only [qRaw,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h ⊢
    dsimp only [c]
    field_simp [S.m_pos.ne']
    nlinarith only [h]
  refine ⟨by simp [ActualPairSlot.t,ActualPairSlot.σ,nl],c,eq,?_⟩
  rw [eq]
  simp [dot3,cross3]
  ring

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_on_the_original_face_the_physical_Maxwell_components_force_the_signed_normal_trace_of_both_native_fold_orders_to_vanish
    (F:ActualC30RMarkedSpinLift A) (τ:M→ℝ) (ψ:∀x,F.PhysicalFiber x) (ρ:M→M)
    (s t:M→ℝ) (E Z:M→SpaceModel) (x:M) (fix:ρ x=x) (S:ActualPairSlot) (X:V3)
    (nl:S.n=0) (tt:t x=S.t)
    (sym:∀i j,A.metric x (A.chart x x) i j=A.metric x (A.chart x x) j i)
    (pos:∀v:V3,v≠0→0<spinPhysicalQuadratic (A.metric x (A.chart x x)) v)
    (zr:(Z x).ofLp=(actualSpinFrame (A.metric x (A.chart x x))).mulVec (cross3 X S.c)):
    let ν:=actualNativeFrameD (A.metric x) (s ∘ (A.chart x).symm) (A.chart x x)
    (∃e b m:ℝ,S.E₁=e • ν ∧ S.B₁=b • ν ∧ S.magnetic=m • ν)→
    let v:=F.markedPhysicalSpinRegularizer τ ψ
    v x^2=v (ρ x)^2 ∧ t x=0 ∧ actualDoubleSwitchedPairing (A:=A) Z s x=0 ∧
      ∀k:Bool,pairedNormalFlux ((if k then v (ρ x) else v x)^2) ((if k then v x else v (ρ x))^2)
        (t x) (actualDoubleSwitchedPairing (A:=A) E s x) (actualDoubleSwitchedPairing (A:=A) Z s x)=0:=by
  intro ν rows v
  obtain ⟨z,_,_,w⟩:=actual_spin_the_genuine_compact_face_Maxwell_normal_components_and_vanishing_lapse_give_the_true_tangent_Z_and_zero_threshold S X ν nl rows
  have h:actualDoubleSwitchedPairing (A:=A) Z s x=0:=by
    unfold actualDoubleSwitchedPairing
    rw [←actual_spin_native_directional_derivative_transfers (A.metric x) (s ∘ (A.chart x).symm) (A.chart x x) (Z x) sym pos,zr,Matrix.mulVec_mulVec,(actual_spin_coframe_dual_exact _ sym pos).1,Matrix.one_mulVec]
    exact w
  refine ⟨by rw [fix],tt.trans z,h,?_⟩
  intro k
  simp [pairedNormalFlux,fix,tt,z,h]

#print axioms actual_spin_the_genuine_compact_face_Maxwell_normal_components_and_vanishing_lapse_give_the_true_tangent_Z_and_zero_threshold
#print axioms actual_spin_on_the_original_face_the_physical_Maxwell_components_force_the_signed_normal_trace_of_both_native_fold_orders_to_vanish
end
end EMClassification.Tod3.SpinEnd