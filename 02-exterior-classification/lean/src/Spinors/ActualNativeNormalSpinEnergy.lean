import integration_tod3.SpinActualNativeSpinEnergyCurrent
import integration_tod3.SpinActualSmoothEnergyPairSymmetry

/-! The exact C30R smooth spin-energy formula on the same written
normal chart at its physical centre. All first/second jets, the
quarter-root multiplier, and the intrinsic divergence are now
produced from the same test field and h. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4 SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_normal_spin_energy
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (τ : SpaceModel→ℝ) (τd : DifferentiableAt ℝ τ x) (τp : 0<τ x) :
    let F := actualNativeRegSpinF z τ
    let a := actualNativeRegSpinA z τ x
    let df := fun i=>normCutSpatialPartial F x i
    let dt := fun i=>normCutSpatialPartial τ x i
    let θ := actualNativeRegSpinTheta z τ x
    let dz := fun i=>actualNativeSpinCov h i z x
    let S := actualHorizontalIntrinsicScalar h x
    4*dot df df+S/2*(F x)^2+a*(2*regularizedDefectSq θ (z x) dz+
        (4/3)*dot (dt-(3*τ x) • θ) (dt-(3*τ x) • θ)) =
      a*(2*sqSpin (actualNativeCovariantDirac h z x)+(4/3)*dot dt dt+S/2*(τ x)^2)+
        actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x := by
  dsimp only
  let F := actualNativeRegSpinF z τ
  let a := actualNativeRegSpinA z τ x
  let df := fun i=>normCutSpatialPartial F x i
  let dt := fun i=>normCutSpatialPartial τ x i
  let θ := actualNativeRegSpinTheta z τ x
  let dz := fun i=>actualNativeSpinPartial i z x
  let N := actualNativeSpinHessianAt h z x
  let R := actualNativePlaneCurv h x
  let S₀ := actualHorizontalIntrinsicScalar h x
  have Q (i : Ix3) := actual_native_normal_spin_frame_first_jet univ isOpen_univ h x
    (mem_univ x) (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) value normal i
  have A (i : Ix3) := (Q i).2.2.2.2
  have dzC : (fun i=>actualNativeSpinCov h i z x)=dz :=
    funext (fun i=>actual_native_normal_spin_first_cov_eq_partial h x i z (A i))
  have D := actual_native_normal_Dirac_first_read h x z (Q 0).2.1 A
  have reg (j : Fin 2) := (hz j).differentiable (by simp) x
  have c (i : Ix3) := actual_native_regularizer_axis_chain z τ x reg τd τp i
  have hchain : normJet (z x) dz=(4*(F x)^4) • θ-(2*τ x) • dt := by
    funext i
    exact (c i).1
  have hf (i : Ix3) : df i=F x*θ i := (c i).2.1
  have dfn : dot df df=(F x)^2*dot θ θ := by
    unfold dot
    rw [hf 0,hf 1,hf 2]
    ring
  have H₂ (j k : Ix3) : ContDiffAt ℝ 2 (fun y=>h y j k) x :=
    ((H j k).of_le (by simp)).contDiffAt
  have inv (j k : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) j k) x :=
    (contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) j k)).differentiable (by simp) x
  have Rₛ (p q : Fin 3) : R p q=R q p :=
    actual_native_normal_plane_curv_pair_symmetry h x value normal H₂ inv
      (Filter.Eventually.of_forall sym) p q
  have S : S₀/2= -(R 0 0+R 1 1+R 2 2) := by
    change actualHorizontalIntrinsicScalar h x/2=_
    rw [actual_native_normal_scalar_curvature_plane_trace h x value normal H sym pos]
    change -2*(R 0 0+R 1 1+R 2 2)/2=_
    ring
  have M (p : Fin 3) := actual_native_normal_spin_Hessian_commutator h H sym pos x value normal z hz p
  have E := actual_regularizer_energy_pair_symmetric (z x) dz N (τ x) θ dt τp R Rₛ
    (M 0) (M 1) (M 2) hchain
  have dC := actual_native_spin_energy_current_normal h H sym pos x value normal z hz τ τd τp
  rw [dzC,D]
  change 4*dot df df+S₀/2*(F x)^2+a*(2*regularizedDefectSq θ (z x) dz+
      (4/3)*dot (dt-(3*τ x) • θ) (dt-(3*τ x) • θ))=
    a*(2*sqSpin (diracJet dz)+(4/3)*dot dt dt+S₀/2*(τ x)^2)+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x
  rw [dfn,S,dC]
  rw [←mul_assoc (4:ℝ) ((F x)^2) (dot θ θ)]
  exact E

#print axioms actual_native_normal_spin_energy
end
end EMClassification.Tod3.SpinClifford
