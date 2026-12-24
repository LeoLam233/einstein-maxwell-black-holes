import C30RSeatEndsTheParameterizedCapScreenWrittenInTheActualGaussianLaunchChartIsPreciselyTheTransformedIntrinsicScreenOfTheSameMaterialAngularActionAndTraceR2
import C30RSeatEndsTheIntrinsicErnstScreenAndTheActualCanonicalCapSeedReadTheSamePositiveParameterAtEveryPointOfItsTrueRotatedReceivingAngleChart
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ContinuousLinearMap Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
variable {H:ClassificationInput (M:=M) (S:=U)}{K:Set (C30RBase H)}{d:K→ℝ}{T I:Type*}[Fintype I]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
variable {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}


/-- On every actual positive live point of either switched page this is equality
of both installed tensors in the same genuine coordinates. The old input rows
are the actual original physical seed in its receiving angle; the scalar/tensor
parameter formulas are those produced for every cut by the bare cofinal family.
The unbounded old angular translation is handled intrinsically. -/
theorem the_table_of_sixteen_genuine_installed_extreme_cap_slots_at_each_positive_parameter_is_the_explicit_sharp_four_metric_of_the_same_original_gaussian_fields_after_the_true_signed_switch_inverse
  {j₀:ℝ→ℝ×C→M}(A₀:(i:C)→OriginalNativeChargedHorizonRoom H j₀ i)
  (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R S)
  (j:T)(s:ℝ)(sS:s∈S)(kind:F.kind (R.label j)=.degenerate)
  (up:Bool)(σ side gap ε:ℝ)(orient:∀t,orientedStationaryTime up t=σ*t)(sg:σ^2=1)(ss:side^2=1)(gp:0<gap)(ep:0<ε)
  (gunit:F.gapUnits (R.label j)=gap)(tunit:F.timeUnits (R.label j)=1)
  (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
  (Φ:ℝ×C→C)(smoothW:ContMDiff (RModel.prod PC) PC ∞ Φ)(W₀:∀x,Φ (0,x)=x)
  (comm:∀t u x,P.eval t (Φ (u,x))=Φ (u,P.eval t x))(Γ:C→ℝ)(tr:C→ℝ×ℝ×ℝ)
  (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
      (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
  (gi:∀t x,Γ (P.eval t x)=Γ x)(ti:∀t x,tr (P.eval t x)=tr x)
  (θ:OpenPartialHomeomorph C Ω)(forward:ContMDiffOn PC PC ∞ θ θ.source)(back:ContMDiffOn PC PC ∞ θ.symm θ.target)
  (original:∀y∈θ.source,
    O.Γ j (1,θ y)=Γ y ∧
    (∀v w:Ω,O.γ j (1,θ y) v w=actualOriginalChargedTangentGram A₀ y
      (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) w)) ∧
    O.Y j (1,θ y)=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0 ∧
    O.W j (1,θ y)=σ • mfderiv PC PC θ y (mfderiv RModel PC (fun t:ℝ=>Φ (t,y)) 0 (1:ℝ)))
  (parameter:∀η:Ω,
    let g:=O.γ j (1,η)
    let v:=O.Y j (1,η)
    let u:=tr (θ.symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
    F.Y j (s,η)=O.Y j (1,η) ∧ F.W j (s,η)=O.W j (1,η))
  (i:C)(z:E):
  let c:=chartAt Ω i
  let a:=c30rTod5CanonicalTravelSlots z
  let β:=a.2.2
  let x:=c.symm β
  let q:=-a.1/ε
  let y:=P.eval q x
  let h:=actualChargedExtremeSignedSwitchInverse L σ side gap ε P θ i
  let Z:=(actualAxisRepack (h z)).2
  let cap:=fun t:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack t).2
  β∈Metric.ball (c i) (A₀ i).d→y∈θ.source→0<a.2.1→
  Z∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target→
  c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm Z).1/gap)=ε*a.2.1→
  mfderiv PC PC c x (mfderiv RModel PC (fun t:ℝ=>Φ (t,x)) 0 (1:ℝ))=
    chargedNativePhysicalDriftVector (A₀ i).A (Γ∘c.symm) β→
  actualCoordinatePull h cap z=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up i s z:=by
  intro c a β x q y h Z cap live ys rp target radius wR
  let γ:=actualOriginalChargedTangentGram A₀
  let X:=fun v:C=>mfderiv RModel PC (fun t:ℝ=>P.eval (σ*t) v) 0 (1:ℝ)
  let W:=fun v:C=>mfderiv RModel PC (fun t:ℝ=>Φ (t,v)) 0 (1:ℝ)
  let Q:=fun v:C=>γ v (X v) (X v)
  let Hs:=fun p:ℝ=>fun v:C=>actualAngularCapCanonicalFactor p (Q v) (tr v).1 (tr v).2.1 (tr v).2.2
  let Gs:=fun p:ℝ=>fun v:C=>Hs p v*Γ v
  let gs:=fun (p:ℝ)(v:C)(u w:TangentSpace PC v)=>
     let l:=actualAngularCapJitter p
     Hs p v*(γ v u w-l*(2+l*Q v)/(1+l*Q v)^2*γ v (X v) u*γ v (X v) w)
  have keep:=the_stationary_motion_of_the_original_charged_angular_room_has_its_true_corotating_vector_and_its_entire_canonical_parameter_family_of_screen_isometries P flow Φ smoothW W₀ comm σ γ Γ tr iso gi ti
  have gIso:∀t m u v,gs s (P.eval t m) (mfderiv PC PC (P.eval t) m u) (mfderiv PC PC (P.eval t) m v)=gs s m u v:=fun t m=> (keep.2.2 s t m).2
  have nIso:Gs s y=Gs s x:=(keep.2.2 s q x).1
  have carry:∀t m,mfderiv PC PC (P.eval t) m (W m)=W (P.eval t m):=keep.1
  let η:=(L.symm Z).2
  have qeq:-(σ*(σ*a.1/ε))=q:=by
    change -(σ*(σ*a.1/ε))= -a.1/ε
    field_simp;linear_combination -a.1*sg
  have eta:η=θ y:=by
    dsimp only [η,Z,h,actualChargedExtremeSignedSwitchInverse]
    simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    change θ (P.eval (-(σ*(σ*a.1/ε))) x)=θ (P.eval q x)
    rw [qeq]
  obtain ⟨OΓ,Oγ,OY,OW⟩:=original y ys
  have paid:=the_true_rotated_angle_readings_of_the_fixed_native_cap_seed_and_its_own_three_potential_Ernst_deformation_are_the_intrinsic_screen_on_every_original_receiving_tangent P flow θ forward back σ s y ys γ Γ tr (O.γ j (1,θ y)) (O.Y j (1,θ y)) (O.Γ j (1,θ y)) Oγ OY OΓ
  have par:=parameter (θ y)
  simp only [θ.left_inv ys] at par
  have normal:F.Γ j (s,η)=Gs s x:=by rw [eta,par.1];exact paid.1.trans nIso
  have screen:∀v w:Ω,F.γ j (s,η) v w=gs s y (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) w):=by
    intro v w;rw [eta,par.2.1];exact paid.2 v w
  have ffY:F.Y j (s,η)=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0:=by rw [eta,par.2.2.1,OY]
  have ffW:F.W j (s,η)=σ • mfderiv PC PC θ y (W y):=by rw [eta,par.2.2.2];exact OW
  let pσ:=fun z:ℝ×C=>P.eval (σ*z.1) z.2
  have mult:ContMDiff RModel RModel ∞ (fun t:ℝ=>σ*t):=contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
  have psm:ContMDiff (RModel.prod PC) PC ∞ pσ:=flow.comp ((mult.comp contMDiff_fst).prodMk contMDiff_snd)
  have id0:∀v:C,pσ (0,v)=v:=by intro v;simp [pσ,P.zero]
  let g:=originalChargedAngularGram (A₀ i).A (chargedGaussianAngleInjection β)
  let Y:=fderiv ℝ (fun w:ℝ×Ω=>c (P.eval (σ*w.1) (c.symm w.2))) (0,β) (1,0)
  let pot:=tr x
  let l:=(1-s)/(1+s)
  let U:=actualExtremeSharpCanonicalAngularWeight s (g Y Y) pot.1 pot.2.1 pot.2.2
  let k:=U • c30rTod5NativeSharpEndScreen g Y l
  have cost:=the_genuine_degenerate_positive_parameter_cap_screen_reads_every_material_tangent_in_the_actual_launch_chart_as_the_same_angular_form_used_by_the_original_scaled_four_metric A₀ pσ psm id0 tr i β live s
  have coeff:Hs s x=U:=cost.1
  have kread:∀u v:Ω,k u v=gs s x (mfderiv PC PC c.symm β u) (mfderiv PC PC c.symm β v):=cost.2.2
  have ksym:∀u v:Ω,k u v=k v u:=by
    intro u v
    change U*(g u v-c30rTod5NativeEndRankCoefficient l (g Y Y)*(g Y u*g Y v))=
      U*(g v u-c30rTod5NativeEndRankCoefficient l (g Y Y)*(g Y v*g Y u))
    have hg:g u v=g v u:=by simp only [g,originalChargedAngularGram_apply,chargedTrueScreenG];ring
    rw [hg];ring
  have βt:β∈c.target:=(A₀ i).sub ((A₀ i).ball (Metric.ball_subset_closedBall live))
  have pull:=the_physical_cap_side_of_the_actual_installed_double_in_its_true_signed_inverse_coordinates_is_exactly_the_stationary_limit_of_the_original_degenerate_end F j s sS kind σ side gap ε sg ss gp ep gunit tunit P flow θ forward back i (gs s) W (Gs s) gIso carry z βt ys rp target radius normal screen ffY ffW k kread ksym
  ext b v
  have answer:=the_explicit_canonical_extreme_limit_on_this_original_corotating_writer_is_the_same_metric_whose_actual_area_and_horizontal_normal_density_are_computed A₀ Γ tr P.eval up i s z b v
  simp only [orient] at answer
  change originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up i s z b v=
      actualNHDegenerateStaticTimeModel k (U*Γ x) a.2.1 (chargedNativePhysicalDriftVector (A₀ i).A (Γ∘c.symm) β) _ _ at answer
  rw [answer,pull,wR]
  change actualNHDegenerateStaticTimeModel k (Hs s x*Γ x) a.2.1 _ _ _=_
  rw [coeff]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_table_of_sixteen_genuine_installed_extreme_cap_slots_at_each_positive_parameter_is_the_explicit_sharp_four_metric_of_the_same_original_gaussian_fields_after_the_true_signed_switch_inverse
