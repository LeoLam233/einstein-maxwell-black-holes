import C30RTod5TheSamePositiveGravityGaussianEventPaysItsWholePhysicalLogClockApertureAndRadialPriceR2
import C30RTod5TheSameNormalizedOrdinaryCountingWriterHasOneUniformAllAnglePhysicalSixSlotPriceBeforeEitherClockChoiceR4
import C30RTod5OneUniformSixSlotScreenUsesOnePhysicalPowerCoefficientForAllActualAngularRoomsTogether
import C30RTod5TheActualGaussianCoordinateVectorIsTheSameExponentiatedRadialVelocityAndCarriesTheOriginalTimeOrientationR4
import C30RTod5TheSameCountedPhysicalEndWriterCoversEveryEventOfItsOwnStationarySaturatedDeepLogRoomR3
import C30RTod5EachTrueSaturatedPhysicalEndEntersTheActualGlobalMatchingBookFromItsOwnLocalClockGerms

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
 [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
local notation "N₄" => C30RTod5GaussianChartModel

/-- The same genuine positive-gravity ordinary end has one physical affine logarithmic clock on its entire deep saturation. Its ordinary absolute inverse price and the exact Rindler spatial frame also pay both relative matching margins without changing its true stationary flow. -/
theorem c30rTod5_the_actual_counted_positive_gravity_end_pays_its_whole_native_log_clock_its_future_cone_and_its_original_log_depth
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet} (c:edgeComponents R.sectionSet)
    (up:Bool) (T κ:ℝ) (Tp:0<T) (kp:0<κ) (D:PhysicalReferenceForOneOriginalMark R c)
    (ch:ChartedSpace (ℝ×ℝ) ↥c.val) (u:↥c.val→ℝ)
    (V:ℝ×↥c.val→M) (K₀:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V K₀ κ)
    {τ:ℝ} (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (I:SpaceTimeModel≃L[ℝ]N₄)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (b:ℝ) (bp:0<b) (ba:b<D.a) (target:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (read:∀a,-Real.log b<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),
        v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y)) :
    let Q:=if up then H else H.horizonTimeReverse
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • K₀ w)
    (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,
      D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩) →
    ∃ w>0,
      let U : Set (OrbitSpace H.flow H.outside):={q|q∈e.source∧Real.exp (-(e q).1)<w}
      ∃ C : C30RTod5ActualDeepEndClock adm U (fun q=>(e q).1),
      ∀r∈Ioo (0:ℝ) w,∀s:ℝ,∀y:↥c.val,
        C.t (J r (s,y))=orientedStationaryTime up (s-(2*κ)⁻¹*Real.log r) ∧ C.ell (J r (s,y))= -Real.log r := by
  classical
  intro Q J base
  let σ := orientedStationaryTime up 1
  have σ₂:σ^2=1 := by cases up <;> norm_num [σ,orientedStationaryTime]
  have sign (x:ℝ) : orientedStationaryTime up x=σ*x := by cases up <;> simp [σ,orientedStationaryTime]
  obtain ⟨wC,m,A,wCp,mp,A₁,actual⟩ :=
    c30rTod5_the_actual_normalized_counted_ordinary_writer_pays_all_its_same_angle_coefficients_with_one_common_native_coercive_price
      R c up T κ Tp D ch u V K₀ model
  have A₀:0≤A:=zero_le_one.trans A₁
  obtain ⟨_,⟨δ,δp,d,dp,space⟩⟩ :=
    c30rTod5_the_same_uniform_actual_angular_slot_prices_pay_one_power_clock_coefficient_and_one_positive_gravity_spatial_radius m A mp A₀
  obtain ⟨rN,rNp,radial⟩ :=
    the_actual_transverse_null_velocity_is_past_for_the_same_normalized_Gaussian_material_writer_of_either_original_time_orientation_on_one_whole_positive_physical_collar R c up T D ch u V K₀ κ model
  have full := model
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ε,εp,fly⟩:=model
  have flow : ∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
      J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w) := by
    intro r rr w s
    exact (fly r ⟨(neg_lt_zero.mpr εp).trans rr.1,rr.2⟩ w).2.1 s
  let η:ℝ:=1/(2*κ^2)
  obtain ⟨t,ρ,wT,wTp,aff,readρ,native,tp⟩ :=
    the_same_counted_positive_gravity_original_end_owns_one_actual_affine_logarithmic_clock_and_its_physical_temporal_price_on_the_entire_genuine_saturated_deep_product
      R c up T κ Tp kp D ch u V K₀ full e b bp ba target read base
  obtain ⟨wV,wVp,wVT,dual⟩:=tp η (by dsimp [η];positivity)
  let ℓ:M→ℝ := fun p=> -Real.log (ρ p)
  let s₀:=min δ 1
  have s₀p:0<s₀:=lt_min δp zero_lt_one
  let br:=κ*s₀^2/2
  have brp:0<br:=by dsimp [br];positivity
  let w:=min b (min ε (min wV (min wC (min rN br))))
  have wp:0<w:=lt_min bp (lt_min εp (lt_min wVp (lt_min wCp (lt_min rNp brp))))
  have wb:w≤b:=min_le_left _ _
  have wε:w≤ε:=(min_le_right _ _).trans (min_le_left _ _)
  have ww (r:ℝ)(rr:r<w):r<b ∧ r<ε ∧ r<wV ∧ r<wC ∧ r<rN ∧ r<br := by
    simpa only [w,lt_min_iff] using rr
  have wT' : w≤wT := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans wVT
  let U : Set (OrbitSpace H.flow H.outside):={q|q∈e.source∧Real.exp (-(e q).1)<w}
  let C₀ := (1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
  let g₀ := κ^2+1+A+(1+|κ|)^2*A
  let c₀ := (1+3*(16*g₀)/d)⁻¹/C₀
  have C₀p:0<C₀:=by dsimp only [C₀];positivity
  have c₀p:0<c₀:=by dsimp only [c₀,g₀];positivity
  have rRead : ∀ p:H.actualOutsideOpen,ℓ p.val=(e (H.actualOrbitProjection p)).1 := by
    intro p
    change -Real.log (ρ p.val)=_
    rw [readρ p,Real.log_exp,neg_neg]
  have g : ∀ (p:H.actualOutsideOpen),H.actualOrbitProjection p∈U→
      ContMDiffAt STModel RModel ∞ t p.val ∧ ContMDiffAt STModel RModel ∞ ℓ p.val ∧
      (∀ v:TVec p.val,FutureCausal H.g H.timeDirection p.val v→
          0<actualStationaryRealTangent (mfderiv STModel RModel t p.val v)) ∧
      ∃ W:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        let P:=fderiv ℝ (actualGraphWriteOwnEndClock p.val W t) 0
        let L:=fderiv ℝ (actualGraphWriteOwnEndClock p.val W ℓ) 0
        Metric.ball P (c₀*‖P‖)⊆H.actualGraphOwnScaledTemporalCone p.val W ∧ ‖L‖≤(2*C₀)*‖P‖ := by
    intro p P
    let r:=Real.exp (-(e (H.actualOrbitProjection p)).1)
    obtain ⟨dsmall,s,y,hp,_⟩ :=
      c30rTod5_every_original_event_over_the_actual_counted_deep_log_collar_is_the_same_material_writer_at_its_native_positive_radius
        R c D e b w bp wb ε wε target read J base up flow p P.1 P.2
    obtain ⟨E,ey,price⟩:=actual y
    obtain ⟨z,Z⟩:=c30rTod5_every_real_time_and_angular_read_has_its_literal_native_gaussian_coordinate r s (E y).1 (E y).2
    let K:=actualSingleNullCollarRead
    let Y:=fun v:SpaceTimeModel=>J (K v).1 ((K v).2.1,E.symm (K v).2.2)
    have Z' : K z=(r,s,E y) := Z
    have rr : axisRead 1 z=r := congrArg Prod.fst Z'
    have mr : (K z).1∈Ioo (0:ℝ) wC := by rw [Z'];exact ⟨dsmall.1,(ww r dsmall.2).2.2.2.1⟩
    have XZ : Y z=p.val := by
      change J (K z).1 ((K z).2.1,E.symm (K z).2.2)=p.val
      rw [Z',E.left_inv ey]
      exact hp
    obtain ⟨f,h₂,h₃,g₂₂,g₂₃,g₃₃,regular,spd,mat,rows,inv,space0⟩ :=
      price z mr (congrArg (fun v:ℝ×ℝ×ℝ×ℝ=>v.2.2) Z')
    have reg : PhysicalRegularAt Y z:=regular
    let ρ₀:=Real.sqrt (2*r/κ)
    have ρp:0<ρ₀:=Real.sqrt_pos.2 (by positivity)
    have sr:ρ₀^2=2*r/κ := Real.sq_sqrt (by positivity)
    have srr:ρ₀^2<s₀^2 := by
      rw [sr,div_lt_iff₀ kp]
      have h: r<κ*s₀^2/2 := (ww r dsmall.2).2.2.2.2.2
      linarith only [h]
    have ρs:ρ₀<s₀ := (sq_lt_sq₀ ρp.le s₀p.le).mp srr
    have ρδ:ρ₀≤δ := ρs.le.trans (min_le_left _ _)
    have ρ₁:ρ₀≤1 := ρs.le.trans (min_le_right _ _)
    have ax : axisRead 1 z=κ*ρ₀^2/2 := by rw [rr,sr];field_simp [kp.ne']
    have fA : |f|≤A := rows 0 0
    have hA : |h₂|≤A := rows 0 2
    have kA : |h₃|≤A := rows 0 3
    have spC := fun b y=>space f h₂ h₃ g₂₂ g₂₃ g₃₃ fA hA kA space0 ρ₀ b y ρp ρδ
    have kr : (K z).1=r := congrArg Prod.fst Z'
    have rrN : (K z).1∈Ioo (0:ℝ) rN := by rw [kr];exact ⟨dsmall.1,(ww r dsmall.2).2.2.2.2.1⟩
    have rad0 := radial (K z).1 rrN
      ((K z).2.1,E.symm (K z).2.2)
    have future : FutureCausal H.g H.timeDirection (Y z) (mfderiv STModel STModel Y z (-σ • eAxis 1)) :=
      c30rTod5_in_the_literal_gaussian_room_the_same_exponential_null_velocity_orients_the_original_radial_leg
        H up J E.symm z (reg.1.mdifferentiableAt (by simp)) rad0.2.1 rad0.2.2
    have zT : axisRead 1 z∈Ioo (0:ℝ) wT := rr.symm ▸ ⟨dsmall.1,dsmall.2.trans_le wT'⟩
    have band : ∀ᶠ v : SpaceTimeModel in 𝓝 z,axisRead 1 v∈Ioo (0:ℝ) wT :=
      ((axisRead 1).continuous.tendsto z).eventually (isOpen_Ioo.mem_nhds zT)
    have rt : c30rTod5GaussianPositiveRawLogClock κ σ=ᶠ[𝓝 z](t∘Y) := by
      filter_upwards [band] with v vv
      have eq := (native (K v).1 vv (K v).2.1 (E.symm (K v).2.2)).2
      rw [sign] at eq
      change σ*(axisRead 0 v - (2*κ)⁻¹*Real.log (axisRead 1 v))=
        t (J (K v).1 ((K v).2.1,E.symm (K v).2.2))
      exact eq.symm
    have rl : c30rTod5GaussianRawLogDepth=ᶠ[𝓝 z](ℓ∘Y) := by
      filter_upwards [band] with v vv
      change -Real.log (axisRead 1 v)= -Real.log (ρ (J (K v).1 ((K v).2.1,E.symm (K v).2.2)))
      rw [(native (K v).1 vv (K v).2.1 (E.symm (K v).2.2)).1]
      rfl
    have pr : original_positive_clock_price H t κ η (axisRead 1 z) (Y z) := by
      rw [rr]
      change original_positive_clock_price H t κ η r (J (K z).1 ((K z).2.1,E.symm (K z).2.2))
      rw [Z']
      exact dual r ⟨dsmall.1,(ww r dsmall.2).2.2.1⟩ s (E.symm (E y))
    obtain ⟨ts,ls,ps,W,_,_,cone,ratio⟩:=
      c30rTod5_the_actual_positive_gravity_log_room_pays_its_same_affine_future_covector_and_both_relative_cone_prices
        H I Y z t ℓ κ σ ρ₀ f h₂ h₃ g₂₂ g₂₃ g₃₃ A d kp ρp ρ₁ σ₂ A₀ dp ax
        reg rt rl spd mat rows spC pr future
    have cTS : ContMDiffAt STModel RModel ∞ t p.val := XZ ▸ ts
    have cLS : ContMDiffAt STModel RModel ∞ ℓ p.val := XZ ▸ ls
    have cf : ∀ v:TVec p.val,FutureCausal H.g H.timeDirection p.val v→
        0<actualStationaryRealTangent (mfderiv STModel RModel t p.val v) := XZ ▸ ps
    refine ⟨cTS,cLS,cf,W,?_,?_⟩
    · exact (show _ from XZ ▸ cone)
    · exact (show _ from XZ ▸ ratio)
  let CD := c30rTod5_actual_deep_end_clock_of_its_true_orbit_local_germs adm U (fun q=>(e q).1)
    t ℓ c₀ (2*C₀) c₀p (mul_pos zero_lt_two C₀p) (fun p _=>rRead p) (fun p _ s=>(aff p.val p.property s).1) g
  refine ⟨w,wp,CD,?_⟩
  intro r rr s y
  have a' := native r ⟨rr.1,rr.2.trans_le wT'⟩ s y
  exact ⟨a'.2,congrArg (fun x:ℝ=> -Real.log x) a'.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_counted_positive_gravity_end_pays_its_whole_native_log_clock_its_future_cone_and_its_original_log_depth
