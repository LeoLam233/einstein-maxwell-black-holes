import C30RTod5OneGenuineCompactAngularRoomPaysItsEllipticityAndWeightedCutoffEnergyFromItsOwnPositiveScreen
import C30RTod5TheTwoNativeHilbertColumnsPayTheirExactOriginalScreenWeakPairAndBothSquaredGradientEnergiesR2
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification.Tod4
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

private theorem actualAngularL2SquareRead
    (ν:Measure Ω)(U:Lp ℝ 2 ν)(u:Ω→ℝ)(uA:(U:Ω→ℝ)=ᵐ[ν]u) :
    Integrable (fun z=>u z^2) ν ∧ (∫ z,u z^2 ∂ν)=‖U‖^2 := by
  have trueReal(x:ℝ):inner ℝ x x=x^2:=by simp [RCLike.inner_apply,pow_two]
  have eq:(fun z=>inner ℝ (U z) (U z))=ᵐ[ν](fun z=>u z^2):=by
    filter_upwards [uA] with z e
    rw [e,trueReal]
  have ii:= L2.integrable_inner (𝕜:=ℝ) U U
  have h : inner ℝ U U=∫ z,inner ℝ (U z) (U z) ∂ν:=L2.inner_def U U
  exact ⟨ii.congr eq,(integral_congr_ae eq).symm.trans (h.symm.trans (real_inner_self_eq_norm_sq U))⟩

/-- In the very same partition square, the already paid local L² norm
and the squared Hilbert energy of the original smooth scalar control
the genuine derivatives of its compactly supported localization. -/
theorem c30rTod5_the_two_native_Rellich_derivatives_are_bounded_by_the_same_original_L2_and_weighted_Einstein_Maxwell_screen_energy
    (ν:Measure Ω)[IsFiniteMeasureOnCompacts ν]
    (u du₁ du₂ χ dχ₁ dχ₂ ρ a b c f:Ω→ℝ)
    (U G₁ G₂:Lp ℝ 2 ν)
    (uRead:(U:Ω→ℝ)=ᵐ[ν]u)
    (fS:ContDiff ℝ ∞ f)(fK:HasCompactSupport f)
    (δ l B C:ℝ)(δp:0<δ)(lp:0<l)(Bp:0≤B)(Cp:0≤C)
    (ρm:AEStronglyMeasurable ρ ν)
    (ρbd:∀ᵐ x ∂ν,δ≤ρ x∧ρ x≤C)
    (en:∀ᵐ x ∂ν,l*(du₁ x^2+du₂ x^2)≤c30rTod5ActualScreenDualPair (a x) (b x) (c x) (du₁ x,du₂ x) (du₁ x,du₂ x))
    (piv:∀ᵐ x ∂ν,0<a x∧0≤c x-(b x)^2/a x)
    (χprice:∀ᵐ x ∂ν,χ x∈Icc (0:ℝ) 1∧|dχ₁ x|≤B∧|dχ₂ x|≤B)
    (prod:∀ᵐ x ∂ν,fderiv ℝ f x (1,0)=χ x*du₁ x+u x*dχ₁ x ∧
      fderiv ℝ f x (0,1)=χ x*du₂ x+u x*dχ₂ x) :
    let F:=fun x=>Real.sqrt (χ x*ρ x) • c30rTod5ActualScreenEnergyPair (a x) (b x) (c x) (du₁ x,du₂ x)
    (G₁:Ω→ℝ)=ᵐ[ν](fun x=>(F x).1)→(G₂:Ω→ℝ)=ᵐ[ν](fun x=>(F x).2)→
    (∫ x,(fderiv ℝ f x (1,0))^2 ∂ν)+(∫ x,(fderiv ℝ f x (0,1))^2 ∂ν)≤
      (2/(δ*l))*(‖G₁‖^2+‖G₂‖^2)+(4*B^2/δ)*(C*‖U‖^2) := by
  classical
  intro F g₁ g₂
  let E:=fun x=>c30rTod5ActualScreenDualPair (a x) (b x) (c x) (du₁ x,du₂ x) (du₁ x,du₂ x)
  let V:=fun x=>(du₁ x,du₂ x)
  have w:∀ᵐ x ∂ν,0≤χ x*ρ x:=by
    filter_upwards [χprice,ρbd] with x p r
    exact mul_nonneg p.1.1 (δp.le.trans r.1)
  let Fac:=fun x v=>Real.sqrt (χ x*ρ x) • c30rTod5ActualScreenEnergyPair (a x) (b x) (c x) v
  have zeros:((0:Lp ℝ 2 ν):Ω→ℝ)=ᵐ[ν](fun _=>0):=Lp.coeFn_zero ℝ 2 ν
  have z₁:((0:Lp ℝ 2 ν):Ω→ℝ)=ᵐ[ν](fun x=>(Fac x (0:Ω)).1):=by
    simpa [Fac,c30rTod5ActualScreenEnergyPair] using zeros
  have z₂:((0:Lp ℝ 2 ν):Ω→ℝ)=ᵐ[ν](fun x=>(Fac x (0:Ω)).2):=by
    simpa [Fac,c30rTod5ActualScreenEnergyPair] using zeros
  obtain ⟨iG,G⟩:=c30rTod5_the_actual_two_L2_column_pairings_are_exactly_the_original_measured_screen_bilinear_integral
    ν a b c ρ χ V (fun _=>0) V piv w G₁ G₂ 0 0 G₁ G₂ g₁ g₂ z₁ z₂ g₁ g₂
  have native:Integrable (fun x=>ρ x*(χ x*E x)) ν∧
      (∫ x,ρ x*(χ x*E x) ∂ν)=‖G₁‖^2+‖G₂‖^2 := by
    have point(x:Ω):
        χ x*ρ x*(c30rTod5ActualScreenDualPair (a x) (b x) (c x) (V x) (V x)+
          c30rTod5ActualScreenDualPair (a x) (b x) (c x) 0 (V x))=ρ x*(χ x*E x):=by
      dsimp [E,V,c30rTod5ActualScreenDualPair]
      ring
    have pe: (fun x=>χ x*ρ x*(c30rTod5ActualScreenDualPair (a x) (b x) (c x) (V x) (V x)+
          c30rTod5ActualScreenDualPair (a x) (b x) (c x) 0 (V x)))=(fun x=>ρ x*(χ x*E x)):=funext point
    change Integrable (fun x=>χ x*ρ x*(c30rTod5ActualScreenDualPair (a x) (b x) (c x) (V x) (V x)+
          c30rTod5ActualScreenDualPair (a x) (b x) (c x) 0 (V x))) ν at iG
    change inner ℝ (G₁+0) G₁+inner ℝ (G₂+0) G₂=∫ x,χ x*ρ x*(
      c30rTod5ActualScreenDualPair (a x) (b x) (c x) (V x) (V x)+
      c30rTod5ActualScreenDualPair (a x) (b x) (c x) 0 (V x)) ∂ν at G
    rw [pe] at iG
    rw [pe] at G
    exact ⟨iG,by simpa only [add_zero,real_inner_self_eq_norm_sq] using G.symm⟩
  obtain ⟨uI,uE⟩:=actualAngularL2SquareRead ν U u uRead
  have uM:AEStronglyMeasurable u ν:=(Lp.aestronglyMeasurable U).congr uRead
  have wbound:∀ᵐ x ∂ν,ρ x*u x^2≤C*u x^2:=
    ρbd.mono (fun x h=>mul_le_mul_of_nonneg_right h.2 (sq_nonneg _))
  have iw:Integrable (fun x=>ρ x*u x^2) ν:=by
    apply (uI.const_mul C).mono' (ρm.mul (uM.pow 2))
    filter_upwards [ρbd,wbound] with x h g
    change ‖ρ x*u x^2‖≤C*u x^2
    rw [Real.norm_of_nonneg (mul_nonneg (δp.le.trans h.1) (sq_nonneg _))]
    exact g
  have ub:(∫ x,ρ x*u x^2 ∂ν)≤C*‖U‖^2:=by
    have p:=integral_mono_ae iw (uI.const_mul C) wbound
    rw [integral_const_mul,uE] at p
    exact p
  have sqInt(v:Ω):Integrable (fun x=>(fderiv ℝ f x v)^2) ν:=by
    let d:=fun x:Ω=>fderiv ℝ f x v
    have dc:Continuous d:=((fS.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
    have dk:HasCompactSupport d:=fK.fderiv_apply ℝ v
    have ss:tsupport (fun x=>d x^2)⊆tsupport d:=by
      apply closure_mono
      intro x h z
      exact h (by simp [z])
    exact (dc.pow 2).integrable_of_hasCompactSupport (dk.of_isClosed_subset isClosed_closure ss)
  exact c30rTod5_the_true_weighted_angular_energy_controls_the_exact_two_localized_trial_derivatives
    ν u du₁ du₂ χ dχ₁ dχ₂ ρ E (fun x=>fderiv ℝ f x (1,0)) (fun x=>fderiv ℝ f x (0,1))
    δ l B (‖G₁‖^2+‖G₂‖^2) (C*‖U‖^2) δp lp Bp (ρbd.mono fun _ h=>h.1)
    en χprice prod iw native.1 (sqInt (1,0)) (sqInt (0,1)) ub native.2.le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_native_Rellich_derivatives_are_bounded_by_the_same_original_L2_and_weighted_Einstein_Maxwell_screen_energy