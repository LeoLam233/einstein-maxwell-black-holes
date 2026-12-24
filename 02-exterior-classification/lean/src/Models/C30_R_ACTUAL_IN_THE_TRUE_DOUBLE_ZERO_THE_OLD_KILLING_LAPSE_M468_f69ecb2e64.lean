import TOD2_C30R_ACTUAL_IN_THE_EXTREME_ZERO_RADIAL_BRANCH_THE_SAME_UNREFLECTED_DIRAC_EQUALITY_FORCES_ZERO_SHIFT_THE_COMPLETE_ORIGINAL_CONFORMASTATIC_METRIC_AND_ITS_SIGNED_DYONIC_FARADAY_ON_ALL_DOC_TANGENTS_M382_R3
import TOD2_FORWARD_KN_ACTUAL_THE_BIFURCATING_CHAMBER_OF_THE_ORIGINAL_ADM_CLOCK_HAS_THE_ACTUAL_RETIMED_UNCONTRACTED_COMPLEX_KOMAR_AND_FARADAY_TENSORS_AS_SMOOTH_ONE_SIDED_FIELDS_AT_THE_IDENTICAL_EDGE_M106
 
/-! In the static equality branch the very same original inverse equations
give d((a⁻¹ T)♭) = -2 sqrt(-g(a⁻¹T,a⁻¹T)) F_θ.  This true uncorrected
Komar identity is obtained algebraically by undoing the correction
using the physical charge and the real Ernst value, not by extending
a stationary clock through any horizon. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_static_double_zero_inverse_gives_the_exact_Komar_maxwell_lapse_relation_before_any_end_geometry
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (r:ℝ) (rc:D.cutRadius<r) (rp:0<r)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let T:=fun z:M=>D.a⁻¹ • H.T z
    let U:=fun z:M=>(1-knActualRawPhysicalMarkedErnst H D z)/2
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    let N:=fun q=>(G.S q).n
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0) →
    (∀q,(p q)^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q) → Complex.normSq Q=1 →
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀x∈H.outside,
      let α:=D.a⁻¹
      let f:= -(H.g x (α • H.T x) (α • H.T x))
      let B:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
      0<f ∧ ∀u v:TVec x,α*actualOriginalKillingTensor H x u v= -2*Real.sqrt f*B x u v := by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q T U t R E₀ Z G K N src preg zero rad extremal phase ss ce ci x hx α f B
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  let cbar:=Complex.mk (Real.cos θ) (-Real.sin θ)
  let ap:0<α:=inv_pos.mpr D.a0
  let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
  let rwD:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
  let o':=knActualOrientationOnIdenticalOriginalRegion rwD D.orientation
  let a:=fun z=>α*D.electric z
  let b:=fun z=>α*D.magnetic z
  let HR:=knActualPhysicalCorrectedRealTwo H' o' a b
  let HI:=actualCorrectedTwistTwo H' o' a b
  let Bstar:=actualOrientedDual D.orientation H.g B
  let Fstar:=actualOrientedDual D.orientation H.g H.F
  have cOne:cbar*c=1:=by
    apply Complex.ext
    · change Real.cos θ*Real.cos θ-(-Real.sin θ)*Real.sin θ=1
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    · change Real.cos θ*Real.sin θ+(-Real.sin θ)*Real.cos θ=0
      ring
  have cNZ:cbar≠0:=by
    intro h
    rw [h,zero_mul] at cOne
    exact zero_ne_one cOne
  have βone:Real.sqrt (Complex.normSq Q)=1:=by rw [extremal,Real.sqrt_one]
  let q:=H.actualOrbitProjection ⟨x,hx⟩
  let j:=N q
  let s:=(1+j⁻¹)⁻¹
  have hn:0<j:=(rad q).2.2
  have sp:0<s:=inv_pos.mpr (add_pos (by norm_num) (inv_pos.mpr hn))
  have met:=kn_actual_the_double_zero_branch_of_one_genuine_original_Dirac_Gauss_equality_has_the_full_conformastatic_original_metric_with_the_literal_Majumdar_Papapetrou_harmonic_scale_on_all_DOC_tangents
    H D mass r rc rp σo σ os sec n un la C θ G K src preg zero rad extremal ss ce ci ⟨x,hx⟩
  have Uf:U x=(((1+j)⁻¹:ℝ):ℂ):=met.2.2.1
  have fSq:f=s^2:=by
    change -(H.g x (T x) (T x))=s^2
    rw [show H.g x (T x) (T x)= -(s^2) from met.2.2.2.2.1,neg_neg]
  have root:Real.sqrt f=s:=by rw [fSq,Real.sqrt_sq sp.le]
  have Us:(1+j)⁻¹-1= -s:=by
    change (1+j)⁻¹-1= -((1+j⁻¹)⁻¹)
    have h₁:1+j≠0:=(add_pos (by norm_num) hn).ne'
    have h₂:1+j⁻¹≠0:=(add_pos (by norm_num) (inv_pos.mpr hn)).ne'
    field_simp [hn.ne',h₁,h₂] <;> ring
  have book:=kn_actual_the_same_signed_original_ADM_fluxes_and_one_reduced_Gauss_mark_per_physical_orbit_give_the_full_original_metric_and_both_unphased_Maxwell_parts_together_with_the_genuine_negative_second_field_and_vacuum_on_the_actual_DOC
    H τ D mass r rc rp σo σ os sec n un la C orient θ G.S K G.fE G.X G.db G.b src zero phase ss ce ci x hx
  have charge:c*knActualOriginalCoulombPotentialAt H D x=U x:=by
    have h:=book.1
    change c*knActualOriginalCoulombPotentialAt H D x=((Real.sqrt (Complex.normSq Q):ℝ):ℂ)*U x at h
    simpa only [βone,Complex.ofReal_one,one_mul] using h
  have read:knActualOriginalCoulombPotentialAt H D x=cbar*U x:=by
    calc
      _=(cbar*c)*knActualOriginalCoulombPotentialAt H D x:=by rw [cOne,one_mul]
      _=_:=by rw [mul_assoc,charge]
  have aa:a x=Real.cos θ*(1+j)⁻¹:=by
    have h:=congrArg Complex.re read
    rw [Uf] at h
    change a x=Real.cos θ*(1+j)⁻¹-(-Real.sin θ)*0 at h
    simpa only [mul_zero,sub_zero] using h
  have bb:b x=(-Real.sin θ)*(1+j)⁻¹:=by
    have h:=congrArg Complex.im read
    rw [Uf] at h
    change b x=Real.cos θ*0+(-Real.sin θ)*(1+j)⁻¹ at h
    simpa only [mul_zero,zero_add] using h
  refine ⟨fSq.symm ▸ sq_pos_of_pos sp,?_⟩
  intro u v
  have inverse:knActualIntrinsicComplexPairRead (H.F x,Fstar x) u v=
      cbar*knActualIntrinsicComplexPairRead (B x,Bstar x) u v:=
    kn_actual_the_inverse_of_the_true_ADM_duality_angle_recovers_the_original_Maxwell_field_and_its_same_oriented_Hodge_on_all_physical_tangents_at_every_original_DOC_event
      H D.orientation θ x hx u v
  have same:knActualIntrinsicComplexPairRead (H.F x,Fstar x) u v=
      cbar*(-(1:ℂ)/2)*knActualIntrinsicComplexPairRead (HR x,HI x) u v:=by
    have h:=(book.2.2.2 u v).2.2.1
    change knActualIntrinsicComplexPairRead (H.F x,Fstar x) u v=
      cbar*(-((Real.sqrt (Complex.normSq Q):ℝ):ℂ)/2)*knActualIntrinsicComplexPairRead (HR x,HI x) u v at h
    simpa only [βone,Complex.ofReal_one] using h
  have cancel:=inverse.symm.trans same
  rw [mul_assoc] at cancel
  have e:=mul_left_cancel₀ cNZ cancel
  have rB:B x u v= -(1/2:ℝ)*HR x u v:=by
    have trace:=congrArg Complex.re e
    change (knActualIntrinsicComplexPairRead (B x,Bstar x) u v).re=
      ((-(1:ℂ)/2)*knActualIntrinsicComplexPairRead (HR x,HI x) u v).re at trace
    have const:-(1:ℂ)/2=((-(1/2:ℝ)):ℂ):=by push_cast <;> ring
    simp only [const,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero] at trace
    exact trace
  have corr:HR x u v=actualOriginalKillingTensor H' x u v-
      2*(a x*H.F x u v+b x*Fstar x u v):=rfl
  have srcB:B x u v=Real.cos θ*H.F x u v+(-Real.sin θ)*Fstar x u v:=rfl
  have prod:a x*H.F x u v+b x*Fstar x u v=(1+j)⁻¹*B x u v:=by rw [aa,bb,srcB];ring
  have retime:=kn_actual_the_exterior_derivative_of_the_genuine_Killing_covector_scales_by_the_original_positive_ADM_clock_on_the_whole_spacetime_without_using_an_outside_only_coordinate_or_a_boundary_clock H α ap x
  have raw:actualOriginalKillingTensor H' x u v=α*actualOriginalKillingTensor H x u v:=
    congrArg (fun z:TVec x→L[ℝ]TVec x→L[ℝ]ℝ=>z u v) retime
  rw [raw,prod] at corr
  rw [root]
  calc
    α*actualOriginalKillingTensor H x u v=2*((1+j)⁻¹-1)*B x u v:=by linear_combination -corr+2*rB
    _=_:=by rw [Us];ring

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_static_double_zero_inverse_gives_the_exact_Komar_maxwell_lapse_relation_before_any_end_geometry
