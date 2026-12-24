import TOD2_REALIZATION_MP_NATIVE_MAXWELL_DUAL_ALGEBRA_R4
import integration_tod3.RecoveryActualGreenKernelNative
import TOD4_LEVI_TABLE_R3
import TOD2_REALIZATION_KN_ACTUAL_CLOCK_SELECTOR_PLATEAUX_NEAR_TRUE_ROOT_R4

/-! The cutoff does not replace the actual Coulomb kernel on any
of the homotopy spheres. It only defines a global smooth extension
to which the exact rectangular Stokes theorem applies. -/
namespace EMClassification.MPCenters
open Set Function Filter Tod3.Recovery Tod4 Tod4.LeviTable ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel

def actualSmoothSingleMPCoulomb (a:SpaceModel) (ε:ℝ) (x:SpaceModel):ℝ:=
  (Real.sqrt (‖x-a‖^2+Real.smoothTransition (1-‖x-a‖^2/ε^2)))⁻¹

theorem mp_actual_same_single_pole_smooth_cutoff_off_center
    (a:SpaceModel) (ε:ℝ) (e:0<ε) :
    ContDiff ℝ ∞ (actualSmoothSingleMPCoulomb a ε)∧
      ∀ x:SpaceModel,ε<‖x-a‖→actualSmoothSingleMPCoulomb a ε x=actualMPGreenKernel a x := by
  let P:=fun x:SpaceModel=>‖x-a‖^2
  let L:=fun x:SpaceModel=>P x+Real.smoothTransition (1-P x/ε^2)
  have V : ContDiff ℝ ∞ P := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have C : ContDiff ℝ ∞ L :=
    V.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub (V.div_const _)))
  have LP (x:SpaceModel):0<L x:=by
    by_cases H:x=a
    · subst x
      simp [L,P,Real.smoothTransition.one_of_one_le]
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr H))) (Real.smoothTransition.nonneg _)
  refine ⟨(C.sqrt (fun x=>(LP x).ne')).inv (fun x=>(Real.sqrt_pos.2 (LP x)).ne'),?_⟩
  intro x X
  have A : 1-P x/ε^2≤0:=by
    have K : 0<ε^2:=sq_pos_of_pos e
    have J : ε^2≤P x:=pow_le_pow_left₀ e.le X.le _
    have H : (1:ℝ)≤P x/ε^2:=(le_div_iff₀ K).mpr (by simpa only [one_mul] using J)
    exact sub_nonpos.mpr H
  unfold actualSmoothSingleMPCoulomb actualMPGreenKernel
  rw [Real.smoothTransition.zero_of_nonpos A,add_zero,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

def actualSingleCoulombSpatialProjection : E →L[ℝ] SpaceModel :=
  (WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i:Ix3=>axisRead i.succ))

theorem mp_actual_one_pole_spatial_projection_slots (i:Ix3) :
    actualSingleCoulombSpatialProjection (eAxis 0)=0∧
    actualSingleCoulombSpatialProjection (eAxis i.succ)=endUnitAxis i := by
  constructor <;> ext j <;> fin_cases j <;> try fin_cases i <;> rfl

def actualSpatialPotentialFluxTwo (u:SpaceModel→ℝ) : Cov2 :=
  fun z=>mpStaticFluxNativeDual (fun i=>normCutSpatialPartial u (actualSingleCoulombSpatialProjection z) i)

theorem mp_actual_spatial_potential_flux_two_smooth_and_closed_where_harmonic
    (u:SpaceModel→ℝ) (C:ContDiff ℝ ∞ u) :
    (∀ i j,ContDiff ℝ ∞ (fun z=>actualSpatialPotentialFluxTwo u z i j))∧
    (∀z,(actualSpatialPotentialFluxTwo u z).transpose= -actualSpatialPotentialFluxTwo u z)∧
    ∀z,actualMPWrittenLaplacian u (actualSingleCoulombSpatialProjection z)=0→
      ∀i j k,exteriorDerivative (actualSpatialPotentialFluxTwo u) z i j k=0 := by
  let P:=actualSingleCoulombSpatialProjection
  let v:=fun i:Ix3=>fun x:SpaceModel=>normCutSpatialPartial u x i
  let W:=fun i:Ix3=>v i∘P
  have Vs (i:Ix3) : ContDiff ℝ ∞ (v i):=
    (C.fderiv_right (by simp)).clm_apply contDiff_const
  have Ws (i:Ix3) : ContDiff ℝ ∞ (W i):=(Vs i).comp P.contDiff
  refine ⟨?_,?_,?_⟩
  · intro i j
    apply ContDiff.neg
    exact ContDiff.sum (fun k _=>contDiff_const.mul (Ws k))
  · intro z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [actualSpatialPotentialFluxTwo,mpStaticFluxNativeDual,
      Fin.sum_univ_three,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,
      eps1203,eps1302,eps2103,eps2301,eps3102,eps3201]
  · intro z h i j k
    let D:=fun (a:Ix4) (b:Ix3)=>chartPartial (W b) z a
    have DS (b:Ix3) (a:Ix4):
        D a b=fderiv ℝ (v b) (P z) (P (eAxis a)):=by
      unfold D chartPartial W
      rw [fderiv_comp z ((Vs b).differentiable (by simp) _) P.differentiableAt,P.fderiv]
      rfl
    have stat (b:Ix3):D 0 b=0:=by rw [DS,mp_actual_one_pole_spatial_projection_slots b |>.1,map_zero]
    have Δ : (∑ b:Ix3,D b.succ b)=0:=by
      have d (b:Ix3): D b.succ b=normCutSpatialPartial (v b) (P z) b:=by
        rw [DS]
        change fderiv ℝ (v b) (P z) (actualSingleCoulombSpatialProjection (eAxis b.succ))=_
        rw [(mp_actual_one_pole_spatial_projection_slots b).2]
        rfl
      exact (Finset.sum_congr rfl (fun b _=>d b)).trans h
    have dw (a b c:Ix4):
        chartPartial (fun z=>actualSpatialPotentialFluxTwo u z b c) z a=
          mpStaticFluxNativeDual (D a) b c:=by
      unfold actualSpatialPotentialFluxTwo mpStaticFluxNativeDual
      let U:=fun q:Ix3=>fun y:E=>leviCivita b c 0 q.succ * W q y
      have g := (HasFDerivAt.fun_sum (u:=Finset.univ)
        (fun q (_:q∈Finset.univ)=>((Ws q).differentiable (by simp) z).hasFDerivAt.const_mul
          (leviCivita b c 0 q.succ))).neg
      have G:=congrArg (fun L:E→L[ℝ]ℝ=>L (eAxis a)) g.fderiv
      change chartPartial (fun y=> -(∑q:Ix3,U q y)) z a=_ at G
      change chartPartial (fun y=> -(∑q:Ix3,U q y)) z a=_
      rw [G]
      simp only [_root_.neg_apply,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,D,chartPartial]
    unfold exteriorDerivative
    rw [dw,dw,dw,norm_MP_native_flux_cyclic_harmonic D stat Δ]

theorem mp_actual_same_single_pole_regularized_is_original_in_whole_outer_germ
    (a:SpaceModel) (ε:ℝ) (e:0<ε) (x:SpaceModel) (X:ε<‖x-a‖) :
    (∀i,normCutSpatialPartial (actualSmoothSingleMPCoulomb a ε) x i=
      normCutSpatialPartial (actualMPGreenKernel a) x i)∧
    actualMPWrittenLaplacian (actualSmoothSingleMPCoulomb a ε) x=0 := by
  have O : IsOpen {x:SpaceModel|ε<‖x-a‖}:=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
  have N := O.eventually_mem X
  have HG : actualSmoothSingleMPCoulomb a ε=ᶠ[𝓝 x] actualMPGreenKernel a:=
    N.mono (mp_actual_same_single_pole_smooth_cutoff_off_center a ε e).2
  have E₀ (i:Ix3): (fun y=>normCutSpatialPartial (actualSmoothSingleMPCoulomb a ε) y i)=ᶠ[𝓝 x]
      (fun y=>normCutSpatialPartial (actualMPGreenKernel a) y i):=by
    filter_upwards [N] with y Y
    have v : actualSmoothSingleMPCoulomb a ε=ᶠ[𝓝 y] actualMPGreenKernel a:=
      (O.eventually_mem Y).mono (mp_actual_same_single_pole_smooth_cutoff_off_center a ε e).2
    exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) v.fderiv_eq
  refine ⟨fun i=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) HG.fderiv_eq,?_⟩
  unfold actualMPWrittenLaplacian
  have A (i:Ix3) : normCutSpatialPartial (fun y=>normCutSpatialPartial (actualSmoothSingleMPCoulomb a ε) y i) x i=
      normCutSpatialPartial (fun y=>normCutSpatialPartial (actualMPGreenKernel a) y i) x i:=
    congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (E₀ i).fderiv_eq
  simp_rw [A]
  exact actual_MP_kernel_is_native_harmonic_off_center a x (fun h=>by rw [h,sub_self,norm_zero] at X; exact (not_lt_of_ge e.le) X)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_same_single_pole_smooth_cutoff_off_center
#print axioms EMClassification.MPCenters.mp_actual_one_pole_spatial_projection_slots
#print axioms EMClassification.MPCenters.mp_actual_spatial_potential_flux_two_smooth_and_closed_where_harmonic
#print axioms EMClassification.MPCenters.mp_actual_same_single_pole_regularized_is_original_in_whole_outer_germ
