import TOD2_FORWARD_KN_ACTUAL_ONLY_LOCAL_TRUE_NORMALIZED_POLAR_FORWARD_FIELDS_ARE_NEEDED_TO_RECOVER_THE_SAME_GLOBAL_PHYSICAL_CYLINDER_AND_ALL_HORIZON_PARAMETERS_M38
import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_ROWS_RECOVER_THE_FULL_UNPHASED_METRIC_MAXWELL_AND_ITS_HODGE_AND_GIVE_THE_ACTUAL_H0528E0F0FD_M213

/-! Change from the actual mass-normalized polar coordinates to the native open latitude chart with its exact derivative, rotate the two physical fields once by the measured electric and magnetic phase, and close the public statement also on the axes. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic Inverse StationaryTransform StationaryRotation StationaryRicci ChartCovariance KNConverse ConverseGlue
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
private def KnActualOriginalKerrNonpolarComparisonImpliesThePublishedExterior
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (a d γ:ℝ) (a0:0≤a) (dn:0≤d) (Qe Qm:ℝ)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (time:NormalizesAtEnd H D.a⁻¹) : Prop :=
    let m:=D.sameADMMass
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(m:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    Complex.mk (Real.cos γ) (Real.sin γ)=restActualChargeNormalizingPhase charge →
    ∀unit:d^2+a^2+β^2=1,
      let k:=knActualRoundParameters m a β d mp a0 unit
      let par:=k.toPhysicalConverse
      let label:=knActualDevelopedLabelsToPhysicalCartesian m (actualRoundLapseScale d) d c R
      let raw:=knActualOriginalRawFlowAndRoundSection H τ D d c R o Q σ
      let h:=knActualQToShiftedCartesian par
      let pol:=knActualUnitPolarToNativeQ m
      let back:=raw∘h∘pol
      let B:=actualOrientedDual D.orientation H.g H.F
      ∀K:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen par:Set E),
        (∀q t,K.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (label (Q q).val)) →
        (∀x∈H.outside,mfderiv STModel STModel K.toFun x (D.a⁻¹ • H.T x)=eAxis 0) →
        (∀z:knActualNativeQRoom (knExteriorOpenRadial par),
          let y:=knActualNativeQToUnitPolar m z.val
          let J:=mfderiv NativeSpaceTimeModel STModel back y
          let r:=axisRead 1 y
          let η:=axisRead 2 y
          let Δ:=(knActualUnitRoundLapse d r)^2
          ∀v w:E,H.g (back y) (J v) (J w)=m^2*knMetric Δ r a (Real.cos η) (Real.sin η) v.ofLp w.ofLp ∧
            (m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (H.F (back y),B (back y)) (J v) (J w)=charge*(knU r a (Real.cos η))^2*knWedges r a (Real.sin η) v.ofLp w.ofLp) →
          MatchesElectricKNAt H k D.a⁻¹ γ ∧ ExteriorClassificationConclusion H

theorem kn_actual_a_physical_Kerr_backchart_with_the_actual_old_metric_and_both_unrotated_Faraday_rows_on_its_nonpolar_set_gives_the_published_global_exterior_with_its_genuine_original_horizon_and_same_two_signed_charges
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (a d γ:ℝ) (a0:0≤a) (dn:0≤d) (Qe Qm:ℝ)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (time:NormalizesAtEnd H D.a⁻¹) :
    KnActualOriginalKerrNonpolarComparisonImpliesThePublishedExterior H D mp a d γ a0 dn Qe Qm c R o Q σ time := by
  unfold KnActualOriginalKerrNonpolarComparisonImpliesThePublishedExterior
  intro m charge β ph unit k par label raw h pol back B K clock gen orig
  let Cθ:=Complex.mk (Real.cos γ) (Real.sin γ)
  have rotated:Cθ*charge=(β:ℂ):=by
    change Complex.mk (Real.cos γ) (Real.sin γ)*charge=_
    rw [ph]
    exact (rest_mass_actual_single_phase_normalizes_signed_charge charge).2
  let F₀:=actualRecoveryUnrotateTensor H.F B (Real.cos γ) (-Real.sin γ)
  let B₀:=actualRecoveryUnrotateTensor H.F B (Real.sin γ) (Real.cos γ)
  have phase(w:M)(v z:TVec w):
      knActualIntrinsicComplexPairRead (F₀ w,B₀ w) v z=Cθ*knActualIntrinsicComplexPairRead (H.F w,B w) v z:=by
    apply Complex.ext
    · change Real.cos γ*(H.F w v z)+(-Real.sin γ)*(B w v z)=Real.cos γ*(H.F w v z)-Real.sin γ*(B w v z)
      ring
    · change Real.sin γ*(H.F w v z)+Real.cos γ*(B w v z)=Real.cos γ*(B w v z)+Real.sin γ*(H.F w v z)
      ring
  apply kn_actual_dimensionally_and_dually_normalized_source_inverse_on_round_polar_legs_proves_the_entire_published_conclusion H D.orientation D.a⁻¹ γ time m a β d mp a0 dn unit K gen
  intro z
  dsimp only
  let y:=knActualNativeQToUnitPolar m z.val
  let J:=mfderiv NativeSpaceTimeModel STModel back y
  let s:=knActualPositiveLatRadius (axisRead 2 z.val)
  let η:=Real.arccos (-axisRead 2 z.val)
  let r:=axisRead 1 z.val/m
  let N:=knActualUnitRoundLapse d r
  obtain ⟨addr,jp⟩:=kn_actual_true_dimensionless_polar_chart_reaches_each_native_nonpolar_point_with_its_original_jacobian m mp z.val z.property.2
  have hZ:h z.val∈knActualShiftedFourCartesianOpen par:=by
    rw [show h z.val=_ from (kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls par 0 0 z).1]
    exact (knActualCartesianWrite par (knActualNativeQProductMap (knExteriorOpenRadial par) z)).property
  have eq:=kn_actual_entire_inverse_cartesian_chart_and_derivative_equal_the_same_original_flow_section_reads H τ D mp a β d a0 dn unit c R o Q σ K clock
  have near:K.invFun=ᶠ[𝓝 (h z.val)] raw:=((knActualShiftedFourCartesianOpen par).isOpen.eventually_mem hZ).mono (fun x hx=>(eq x hx).1)
  have ir:MDifferentiableAt STModel STModel raw (h (pol y)):=by
    rw [show pol y=z.val from addr]
    exact ((K.inv_smooth.contMDiffAt ((knActualShiftedFourCartesianOpen par).isOpen.mem_nhds hZ)).mdifferentiableAt (by simp)).congr_of_eventuallyEq near.symm
  have dh:MDifferentiableAt STModel STModel h (pol y):=by
    rw [show pol y=z.val from addr]
    exact mdifferentiableAt_iff_differentiableAt.mpr ((kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole par z.val z.property.2).differentiableAt (by simp))
  have po:MDifferentiableAt STModel STModel pol y:=mdifferentiableAt_iff_differentiableAt.mpr ((kn_actual_dimensionless_polar_chart_and_azimuth_are_smooth_and_have_the_exact_true_tangent m y 0).1.differentiable (by simp) y)
  let vel:=fun v:Inverse.V4=>mfderiv STModel STModel K.invFun (h z.val) (fderiv ℝ h z.val (knActualNativeLatitudeVelocityFromUnitPolar m s v))
  have jj(v:E):J v=vel v.ofLp:=by
    let Dcomp : E→L[ℝ]E := mfderiv STModel STModel (h∘pol) y
    let Draw : E→L[ℝ]E := mfderiv STModel STModel raw (h (pol y))
    let Dinv : E→L[ℝ]E := mfderiv STModel STModel K.invFun (h z.val)
    have e₁ : J v = Draw (Dcomp v) :=
      mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel) y ir (dh.comp y po) v
    have d₁ : Dcomp = fderiv ℝ (h∘pol) y := mfderiv_eq_fderiv
    have hd : DifferentiableAt ℝ h (pol y) := mdifferentiableAt_iff_differentiableAt.mp dh
    have pd : DifferentiableAt ℝ pol y := mdifferentiableAt_iff_differentiableAt.mp po
    have d₂ : fderiv ℝ (h∘pol) y = (fderiv ℝ h (pol y)).comp (fderiv ℝ pol y) :=
      fderiv_comp y hd pd
    have turn : Dcomp v=fderiv ℝ h z.val (knActualNativeLatitudeVelocityFromUnitPolar m s v.ofLp) :=
      calc
        _=fderiv ℝ h (pol y) (fderiv ℝ pol y v) :=
          congrArg (fun L : E→L[ℝ]E => L v) (d₁.trans d₂)
        _=_ := congrArg₂ (fun (L:E→L[ℝ]E) (v:E)=>L v)
          (congrArg (fun u:E => fderiv ℝ h u) addr) (jp v)
    let Drow : E→L[ℝ]E := mfderiv STModel STModel raw (h z.val)
    have hz : h (pol y) = h z.val := congrArg h (show pol y=z.val from addr)
    let Jraw (w:E) : E→L[ℝ]E := mfderiv STModel STModel raw w
    have g₀ : Jraw (h (pol y)) = Jraw (h z.val) := congrArg Jraw hz
    have e₀ : Draw = Drow := g₀
    have e₁' : Dinv = Drow := (eq _ hZ).2
    have e₂ : Draw = Dinv := e₀.trans e₁'.symm
    exact e₁.trans (congrArg₂ (fun (L:E→L[ℝ]E) (a:E)=>L a) e₂ turn)
  have atPoint:back y=K.invFun (h z.val):=by change raw (h (pol y))=_;rw [show pol y=z.val from addr,(eq _ hZ).1]
  obtain ⟨_,gap,_,_⟩:=kn_actual_original_mass_unit_and_actual_nonpolar_inverse_recover_both_dimensional_writes m a β d γ mp a0 dn unit z 0 0
  have N2:N^2=(r-1)^2-d^2:=Real.sq_sqrt gap.le
  intro v w
  let model:=knU r a (Real.cos η)^2*knWedges r a (Real.sin η) v w
  have source:=orig z (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  have g:H.g (back y) (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))=m^2*knMetric (N^2) r a (Real.cos η) (Real.sin η) v w:=source.1
  have E₁:(m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (H.F (back y),B (back y)) (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))=charge*model:=by
    have h := source.2
    change (m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (H.F (back y),B (back y)) (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w)) =
      charge*(knU r a (Real.cos η))^2*knWedges r a (Real.sin η) v w at h
    exact h.trans (mul_assoc _ _ _)
  have both:(m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (F₀ (back y),B₀ (back y)) (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))=(β:ℂ)*model:=by
    rw [phase]
    calc _=Cθ*((m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (H.F (back y),B (back y)) (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))):=by ring
         _=_:=by rw [E₁,←mul_assoc,rotated]
  have move {A : Type} (P : M → E → E → A) :
      P (back y) (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w)) =
        P (K.invFun (h z.val)) (vel v) (vel w) := by
    have e₁ : (J (WithLp.toLp 2 v):E) = vel v := jj (WithLp.toLp 2 v)
    have e₂ : (J (WithLp.toLp 2 w):E) = vel w := jj (WithLp.toLp 2 w)
    exact (congrArg (fun x : M => P x (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))) atPoint).trans
      (congrArg₂ (P (K.invFun (h z.val))) e₁ e₂)
  have g' := (move (fun x u v => H.g x u v)).symm.trans g
  have both' := (move (fun x u v => (m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (F₀ x,B₀ x) u v)).symm.trans both
  have hmetric:(m⁻¹)^2*H.g (K.invFun (h z.val)) (vel v) (vel w)=knMetric ((r-1)^2-d^2) r a (Real.cos η) (Real.sin η) v w:=by
    rw [g',N2]
    calc _=(m⁻¹*m)^2*knMetric ((r-1)^2-d^2) r a (Real.cos η) (Real.sin η) v w:=by ring
         _=_:=by rw [inv_mul_cancel₀ mp.ne',one_pow,one_mul]
  have both'' : (m⁻¹:ℂ)*knActualIntrinsicComplexPairRead
      (F₀ (K.invFun (h z.val)),B₀ (K.invFun (h z.val))) (vel v) (vel w) =
      (β:ℂ)*(knU r a (Real.cos η))^2*knWedges r a (Real.sin η) v w :=
    both'.trans (mul_assoc _ _ _).symm
  let W : ℂ := knActualIntrinsicComplexPairRead
    (F₀ (K.invFun (h z.val)), B₀ (K.invFun (h z.val))) (vel v) (vel w)
  let model' : ℂ := (β:ℂ)*(knU r a (Real.cos η))^2*knWedges r a (Real.sin η) v w
  have b' : (m⁻¹:ℂ)*W = model' := both''
  have re := congrArg Complex.re b'
  have im := congrArg Complex.im b'
  have leftR : ((m⁻¹:ℂ)*W).re=m⁻¹*F₀ (K.invFun (h z.val)) (vel v) (vel w) := by
    rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  have leftI : ((m⁻¹:ℂ)*W).im=m⁻¹*B₀ (K.invFun (h z.val)) (vel v) (vel w) := by
    rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rfl
  refine ⟨hmetric,?_,?_⟩
  · change m⁻¹*F₀ (K.invFun (h z.val)) (vel v) (vel w)=model'.re
    exact leftR.symm.trans re
  · change m⁻¹*B₀ (K.invFun (h z.val)) (vel v) (vel w)=model'.im
    exact leftI.symm.trans im

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_physical_Kerr_backchart_with_the_actual_old_metric_and_both_unrotated_Faraday_rows_on_its_nonpolar_set_gives_the_published_global_exterior_with_its_genuine_original_horizon_and_same_two_signed_charges
