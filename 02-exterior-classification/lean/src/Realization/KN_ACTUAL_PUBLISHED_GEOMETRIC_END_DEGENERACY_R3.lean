
import TOD2_REALIZATION_KN_ACTUAL_ROOT_KILLING_SURFACE_GRAVITY_R5
import TOD2_REALIZATION_KN_ACTUAL_SQUARE_IS_PUBLISHED_MODEL_R3

/-! The actual frozen Killing-generator computation reads the exact
published normalized ingoing metric and its radial conormal. -/
namespace EMClassification.KNConverse
open Set Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1880000

theorem kn_actual_same_root_pays_published_end_degeneracy (p:KNParameters) :
    p.GeometricEndDegeneracy := by
  let P:=p.toPhysicalConverse
  let R:=outer P
  let A:=radialA P
  let κ:=(R-P.M)/A R
  have rP:R=p.outerRadius:=p.actual_converse_has_published_root
  have M:P.M=p.mass:=rfl
  have spin:P.spin=p.spin:=rfl
  have r₀ : 0<R:=P.mass_pos.trans_le (kn_original_root_exact_and_nonnegative P R).2.2
  have a₀ : 0<A R:=by unfold A radialA; positivity
  have d₀ : radialDelta P R=0:=by
    rw [(kn_original_root_exact_and_nonnegative P R).1]
    change (R-R)*(R-innerRoot P)=_
    ring
  have Ω : p.rootAngularVelocity=P.spin/A R:=by
    unfold KNParameters.rootAngularVelocity A radialA
    rw [rP,spin]
  refine ⟨κ,?_,?_⟩
  · intro z Z
    let s:=1-z^2
    let S:=fun r=>sigma P r s
    have hs:s≤1:=by unfold s; linarith only [sq_nonneg z]
    have S₀ : 0<S R:=by
      unfold S sigma radialA s
      nlinarith only [sq_pos_of_pos r₀,mul_nonneg (sq_nonneg P.spin) (sq_nonneg z)]
    have Ses (r:ℝ):S r=r^2+p.spin^2*z^2:=by
      unfold S sigma radialA s
      rw [spin]
      ring
    have PE : p.ingoingGeneratorRadial z=S R/A R:=by
      unfold KNParameters.ingoingGeneratorRadial
      rw [Ω,←spin]
      change 1-P.spin*(P.spin/A R)*s=S R/A R
      field_simp [a₀.ne']
      unfold S sigma A
      ring
    have Fn : (fun r=>p.ingoingGeneratorNorm r z)=actualRootKillingSquare P 1 s:=by
      funext r
      unfold KNParameters.ingoingGeneratorNorm actualRootKillingSquare signedCollarSquare
      change (-(p.delta r)*(1-p.spin*p.rootAngularVelocity*s)^2+
        s*((r^2+p.spin^2)*p.rootAngularVelocity-p.spin)^2)/(r^2+p.spin^2*z^2)=_
      rw [Ω,←p.actual_converse_has_published_delta r,←Ses,←spin]
      change (-(radialDelta P r)*(1-P.spin*(P.spin/A R)*s)^2+
        s*(A r*(P.spin/A R)-P.spin)^2)/S r=_
      ring
    refine ⟨?_,PE.symm ▸ div_pos S₀ a₀,?_⟩
    · rw [←rP,show p.ingoingGeneratorNorm R z=actualRootKillingSquare P 1 s R from congrFun Fn R]
      unfold actualRootKillingSquare signedCollarSquare
      rw [d₀]
      change -(0:ℝ)/(S R)*(1-P.spin*s*(P.spin/A R))^2+
        2*1*(1-P.spin*s*(P.spin/A R))*0+S R*0^2+
        s/(S R)*(A R*(P.spin/A R)-P.spin*1)^2=0
      have J:A R*(P.spin/A R)-P.spin*1=0:=by field_simp [a₀.ne']; ring
      rw [J]
      ring
    · rw [←rP,Fn,PE,(kn_actual_frozen_rootKilling_norm_derivative P 1 s hs).deriv]
      change -(2*R-2*P.M)*S R/(A R)^2= -2*((R-P.M)/A R)*(S R/A R)
      ring
  · unfold κ
    rw [div_eq_zero_iff]
    simp only [a₀.ne',or_false]
    change (outer P-P.M=0) ↔ _
    unfold outer gap
    rw [add_sub_cancel_left]
    have q0 : 0≤p.qsq:=by unfold KNParameters.qsq; positivity
    rw [show P.charge^2=p.qsq from Real.sq_sqrt q0,M,spin]
    have d : 0≤p.mass^2-p.spin^2-p.qsq:=by
      unfold KNParameters.qsq
      linarith only [p.discriminant_nonneg]
    unfold KNParameters.qsq
    constructor
    · intro E
      have J:(Real.sqrt (p.mass^2-p.spin^2-(p.electric^2+p.magnetic^2)))^2=
          p.mass^2-p.spin^2-(p.electric^2+p.magnetic^2):=Real.sq_sqrt d
      rw [E,zero_pow (by decide : (2:ℕ)≠0)] at J
      linarith only [J]
    · intro E
      rw [show p.mass^2-p.spin^2-(p.electric^2+p.magnetic^2)=0 from by linarith only [E],Real.sqrt_zero]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_root_pays_published_end_degeneracy
