import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_ROWS_RECOVER_THE_FULL_UNPHASED_METRIC_MAXWELL_AND_ITS_HODGE_AND_GIVE_THE_ACTUAL_H0528E0F0FD_M213
import TOD2_C30R_ACTUAL_THE_DIMENSIONFUL_DIFFERENTIAL_OF_THE_GENUINE_INVERSE_POLAR_CHART_HAS_THE_ORIGINAL_UNIT_KILLING_COLUMN_AND_THE_UNIT_MARKED_CLOCK_ON_EVERY_VELOCITY_M370_R5
import integration_tod3.RecoveryActualRoundPreInverse

/-! Real mass normalization and the original, signed duality phase in the physical Kerr chart. The zero-charge and equatorial loci require no case-dependent choice of argument. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic Inverse StationaryTransform StationaryRotation StationaryRicci ChartCovariance KNConverse ConverseGlue
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_the_true_unphased_original_Maxwell_tensor_and_its_own_hodge_on_every_velocity_of_a_real_polar_event_have_the_Kerr_Newman_bivector_with_the_two_signed_original_ADM_charges_even_in_vacuum
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (E₁ q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0 ∧ (slots q).magnetic=0)
    (x:M) (hx:x∈H.outside) (J:E→L[ℝ]TVec x) (r a η:ℝ) (rp:0<r):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let m:=D.sameADMMass
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(m:ℂ)
    let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H D x)/2
    let δ:=Complex.normSq (chiAngle U (Real.pi/2))
    let T : E := D.a⁻¹ • (H.T x:E)
    let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let W:=knActualOriginalSectionPrimitiveCLM (H.g x) T dt δ
    let j:=knActualUnitDevelopedPhysicalPolarDifferential m J
    let F:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    let B:=actualOrientedDual D.orientation H.g H.F
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    U=knU r a (Real.cos η) →
    (∀v,j (invCylinder r a (Real.cos η) (Real.sin η) v)=j v-W (j v) • T) →
    (∀v w:E,(m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (F x) (J v) (J w)=cylinderSelfDual a (Real.sin η) v.ofLp w.ofLp) →
      ∀v w:E,
        let Maxwell:=Q*(knU r a (Real.cos η))^2*knWedges r a (Real.sin η) v.ofLp w.ofLp
        (m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (H.F x,B x) (J v) (J w)=Maxwell ∧
        m⁻¹*H.F x (J v) (J w)=Maxwell.re ∧ m⁻¹*B x (J v) (J w)=Maxwell.im:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro m far Qe Qm Q U δ T dt W j F B phase ss ec ei u inv selfdual
  let β:=Real.sqrt (Complex.normSq Q)
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  let cbar:=Complex.mk (Real.cos θ) (-Real.sin θ)
  have cancel:cbar*c=1:=by
    apply Complex.ext
    · change Real.cos θ*Real.cos θ-(-Real.sin θ)*Real.sin θ=1
      nlinarith only [Real.cos_sq_add_sin_sq θ]
    · change Real.cos θ*Real.sin θ+(-Real.sin θ)*Real.cos θ=0
      ring
  have measured:c*Q=(β:ℂ):=by
    change Complex.mk (Real.cos θ) (Real.sin θ)*Q=_
    rw [phase]
    exact (rest_mass_actual_single_phase_normalizes_signed_charge Q).2
  have charge:cbar*(β:ℂ)=Q:=by rw [←measured,←mul_assoc,cancel,one_mul]
  have old:=kn_actual_the_same_signed_original_ADM_fluxes_and_one_reduced_Gauss_mark_per_physical_orbit_give_the_full_original_metric_and_both_unphased_Maxwell_parts_together_with_the_genuine_negative_second_field_and_vacuum_on_the_actual_DOC H τ D mp s sc sp σo σ os sec n un la C orient θ slots K E₁ X db b₀ source zero phase ss ec ei x hx
  let oldPair:ChartBilinear×ChartBilinear:=(H.F x,B x)
  let cv:=invCylinder r a (Real.cos η) (Real.sin η)
  let d₀:=Dscale r a (Real.cos η)
  have dc:(d₀:ℂ)=U*star U:=by rw [u];exact (actual_round_potential_inverse_scale r a (Real.cos η) rp).1
  have nz:star U≠0:=by rw [u];exact (actual_round_potential_inverse_scale r a (Real.cos η) rp).2
  have ratio:(U/star U)*(d₀:ℂ)=U^2:=by
    rw [dc]
    calc (U/star U)*(U*star U)=(star U/star U)*U^2:=by ring
         _=U^2:=by rw [div_self nz,one_mul]
  have each (A:ChartBilinear) (v w:Inverse.V4):
      m*A (j v) (j w)=m⁻¹*A (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w)):=by
    let av : E := J (WithLp.toLp 2 v)
    let bv : E := J (WithLp.toLp 2 w)
    have scal : A (m⁻¹ • av) (m⁻¹ • bv)=(m⁻¹)^2*A av bv := by
      rw [(A (m⁻¹ • av)).map_smul,A.map_smul]
      change m⁻¹*(m⁻¹*A av bv)=_
      ring
    change m*A (m⁻¹ • av) (m⁻¹ • bv)=m⁻¹*A av bv
    rw [scal]
    calc _=(m*m⁻¹)*(m⁻¹*A av bv):=by ring
         _=_:=by rw [mul_inv_cancel₀ mp.ne',one_mul]
  have scaled (A:ChartBilinear×ChartBilinear) (v w:Inverse.V4):
      (m:ℂ)*knActualIntrinsicComplexPairRead A (j v) (j w)=
      (m⁻¹:ℂ)*knActualIntrinsicComplexPairRead A (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w)):=by
    rw [←Complex.ofReal_inv]
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        knActualIntrinsicComplexPairRead]
      exact each A.1 v w
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
        knActualIntrinsicComplexPairRead]
      exact each A.2 v w
  have transformed(v w:Inverse.V4):(m:ℂ)*knActualIntrinsicComplexPairRead (F x) (j v) (j w)=cylinderSelfDual a (Real.sin η) v w:=(scaled (F x) v w).trans (selfdual _ _)
  intro v w Maxwell
  have raw:knActualIntrinsicComplexPairRead oldPair (j v.ofLp) (j w.ofLp)=
      cbar*((β:ℂ)*(U/star U))*knActualIntrinsicComplexPairRead (F x) (j (cv v.ofLp)) (j (cv w.ofLp)):=by
    change _=cbar*((β:ℂ)*(U/star U))*knActualIntrinsicComplexPairRead (F x) (j (invCylinder r a (Real.cos η) (Real.sin η) v.ofLp)) (j (invCylinder r a (Real.cos η) (Real.sin η) w.ofLp))
    rw [inv v.ofLp,inv w.ofLp]
    exact (old.2.2.2 (j v.ofLp) (j w.ofLp)).2.2.2.1
  have model:(m⁻¹:ℂ)*knActualIntrinsicComplexPairRead oldPair (J v) (J w)=Maxwell:=by
    calc _=(m:ℂ)*knActualIntrinsicComplexPairRead oldPair (j v.ofLp) (j w.ofLp):=(scaled oldPair v.ofLp w.ofLp).symm
         _=(cbar*(β:ℂ))*(U/star U)*((m:ℂ)*knActualIntrinsicComplexPairRead (F x) (j (cv v.ofLp)) (j (cv w.ofLp))):=by rw [raw];ring
         _=Q*(U/star U)*((d₀:ℂ)*knWedges r a (Real.sin η) v.ofLp w.ofLp):=by
             rw [charge,transformed]
             exact congrArg (fun z:ℂ=>Q*(U/star U)*z) (Inverse.exact_pulled_self_dual rp (Real.sin_sq_add_cos_sq η) v.ofLp w.ofLp)
         _=Q*((U/star U)*(d₀:ℂ))*knWedges r a (Real.sin η) v.ofLp w.ofLp:=by ring
         _=Maxwell:=by rw [ratio,u]
  let W₀:ℂ := knActualIntrinsicComplexPairRead oldPair (J v) (J w)
  have mdl : (m⁻¹:ℂ)*W₀ = Maxwell := model
  have realpart : ((m⁻¹:ℂ)*W₀).re=m⁻¹*H.F x (J v) (J w) := by
    rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  have imagpart : ((m⁻¹:ℂ)*W₀).im=m⁻¹*B x (J v) (J w) := by
    rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rfl
  exact ⟨model,realpart.symm.trans (congrArg Complex.re mdl),imagpart.symm.trans (congrArg Complex.im mdl)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_unphased_original_Maxwell_tensor_and_its_own_hodge_on_every_velocity_of_a_real_polar_event_have_the_Kerr_Newman_bivector_with_the_two_signed_original_ADM_charges_even_in_vacuum
