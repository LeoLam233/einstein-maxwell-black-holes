import C30RSeatEndsTheOriginalStationaryAndMaterialAngularMotionsOfOneCountedChargedScreenHaveTheirOwnSingleEffectivePhysicalCircleWithoutAssumingAnyFixedMarkR2
import C30RSeatEndsAnActualSmoothStationaryAngleSymmetryPreservingTheSameIntrinsicMaterialVelocityCommutesWithItsUniqueAllTimeDriftFlow
import C30RTod5TheActualCountedZeroGravityMaterialWriterAlreadySuppliesItsOwnPositiveSmoothStationarySolenoidalAngularDensityR3
import C30RSeatEndsTheMaterialDriftOfTheOriginalChargedZeroGravityHorizonReturnsOnItsWholeAngularBodyAtARealPositiveTimeWithoutAssumingAnAngularCircleR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
private theorem originalDriftVectorsWithTheirSameTrueChartReadingCoincide
 {V W:(x:C)→TangentSpace PC x} (h:∀x:C,mfderiv PC PC (chartAt Y x) x (V x)=mfderiv PC PC (chartAt Y x) x (W x)):V=W:=by
 funext x
 let e:=chartAt Y x
 have xe:x∈e.source:=mem_chart_source _ _
 have ct:e x∈e.target:=e.map_source xe
 have p:=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=x)).contMDiffAt (e.open_source.mem_nhds xe)).mdifferentiableAt (by simp)
 have q:=((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=x)).contMDiffAt (e.open_target.mem_nhds ct)).mdifferentiableAt (by simp)
 have eq:(e.symm∘e:C→C)=ᶠ[𝓝 x]id:=(e.open_source.eventually_mem xe).mono (fun z Z=>e.left_inv Z)
 have invert(a:TangentSpace PC x):mfderiv PC PC e.symm (e x) (mfderiv PC PC e x a)=a:=by
   have hh:=mfderiv_comp_apply x q p a
   rw [eq.mfderiv_eq,mfderiv_id] at hh
   exact hh.symm
 exact (invert (V x)).symm.trans ((congrArg (mfderiv PC PC e.symm (e x)) (h x)).trans (invert (W x)))

/-- The actual angular tangent of the stationary symmetry of this same
Gaussian reference transports the current dual to dΓ+Γh. Global ODE
uniqueness then identifies its commutator with the original material flow;
their effective circle is deduced on this physical angle, without prescribing
any original fixed mark or a spherical identification. -/
theorem the_true_counted_stationary_action_commutes_with_the_actual_material_flow_of_its_own_stationary_normalized_density_and_generates_at_most_one_effective_axial_circle
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (up:Bool)(T:ℝ)(ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(q:ℝ×↥c.val)→TVec (V q))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
 (period:∃s>0,∀x∈c.val,F s x=x)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 let QH:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>QH.actualExpBase (V w,r • N w)
 ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:↥c.val→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (invariant:∀s x,Γ (D.P.eval s x)=Γ x)
 (W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val)
 (read:∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (curve:∀x,IsMIntegralCurve (fun s:ℝ=>Φ (x,s)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)),
 let P:=D.P.eval
 let Q:=fun (s:ℝ)(x:↥c.val)=>Φ (x,s)
 let γ:=actualOriginalChargedTangentGramCLM A
 (∀s x,mfderiv PC PC (P s) x (W x)=W (P s x)) ∧
 (∀s t x,P s (Q t x)=Q t (P s x)) ∧ ((∀s x,P s x=x ∧ Q s x=x) ∨ ∃(Ω k:ℝ)(Z:ℝ→↥c.val→↥c.val),
     (0<Ω ∨ 0<k) ∧ (∀s t x,Z (s+t) x=Z s (Z t x)) ∧ (∀x,Z 0 x=x) ∧
     ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>Z z.1 z.2) ∧
     (∀t x u v,γ (Z t x) (mfderiv PC PC (Z t) x u) (mfderiv PC PC (Z t) x v)=γ x u v) ∧
     (∀t,(∀x,Z t x=x)↔∃n:ℤ,t=(n:ℝ)*(2*Real.pi)) ∧
     (∀t x,P t x=Z (Ω*t) x ∧ Q t x=Z (k*t) x) ∧
     ∀x,(mfderiv RModel PC (fun t=>P t x) 0 (1:ℝ) : Y)=Ω • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Y) ∧
       (mfderiv RModel PC (fun t=>Q t x) 0 (1:ℝ) : Y)=k • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Y)):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 dsimp only
 intro A owns Γ gs gp pde invariant W Φ read sm init curve grp
 let P:=D.P.eval
 let Q:=fun (s:ℝ)(x:↥c.val)=>Φ (x,s)
 let γ:=actualOriginalChargedTangentGramCLM A
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ geom.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩

 letI:MetricSpace ↥c.val:=TopologicalSpace.metrizableSpaceMetric ↥c.val
 letI:LocallyPathConnectedSpace ↥c.val:=ChartedSpace.locallyPathConnectedSpace (H:=Y) _
 letI:PathConnectedSpace ↥c.val:=pathConnectedSpace_iff_connectedSpace.mpr inferInstance
 obtain ⟨B,_⟩:=c30rTod5_the_same_actual_charged_angular_book_can_be_chosen_with_its_literal_native_gram A
 have checked:=model
 obtain ⟨_,_,_,_,_,_,_,_,Ps,_,_,_,_,_,_,_,_,_,δ,dp,fly⟩:=checked
 obtain ⟨t₀,t₀p,fix⟩:=period
 have preserved(s:ℝ):=
   c30rTod5_the_native_gaussian_motion_tensor_equalities_hold_for_the_same_intrinsic_screen_and_drift
     A (D.P.eval s) (Ps.comp (contMDiff_const.prodMk contMDiff_id)) (by
       intro x
       let e:=chartAt Y x
       let y:=D.P.eval s x
       let q:=chartAt Y y
       let σ:Y→Y:=q∘D.P.eval s∘e.symm
       have xe:x∈e.source:=mem_chart_source _ _
       have yq:y∈q.source:=mem_chart_source _ _
       have eqp:D.P.eval s (e.symm (e x))=y:=congrArg (D.P.eval s) (e.left_inv xe)
       have eq:σ (e x)=q y:=congrArg q eqp
       have hb:σ (e x)∈Metric.ball (q y) (A y).d:=eq.symm ▸ Metric.mem_ball_self (A y).positive.2
       have L:=the_stationary_angle_action_of_the_original_counted_zero_gravity_end_itself_transports_all_eight_of_its_actual_charged_angular_fields
         R c D up T ch u V N model ⟨t₀,t₀p,fix⟩ A (fun i=>(owns i).2) s x y (e x)
         (Metric.mem_ball_self (A x).positive.2) (eqp.symm ▸ yq) hb
       have H₁:=L.2.1
       have g₁:=L.2.2.1
       change (∀v:Y,chargedTrueScreenH (A x).A (chargedGaussianAngleInjection (e x)) v=
         chargedTrueScreenH (A y).A (chargedGaussianAngleInjection (σ (e x))) (fderiv ℝ σ (e x) v)) at H₁
       change (∀v w:Y,chargedTrueScreenG (A x).A (chargedGaussianAngleInjection (e x)) v w=
         chargedTrueScreenG (A y).A (chargedGaussianAngleInjection (σ (e x))) (fderiv ℝ σ (e x) v) (fderiv ℝ σ (e x) w)) at g₁
       rw [eq] at H₁ g₁
       exact ⟨H₁,g₁⟩)
 let f : c30rTod5ActualSmoothAngularTrialFunctions («Y»:=↥c.val):=⟨⟨Γ,gs.continuous⟩,gs⟩
 have actual:W=B.current f:=by
   apply originalDriftVectorsWithTheirSameTrueChartReadingCoincide
   intro y
   have c₀:=mem_chart_source Y y
   have c₁:=Metric.mem_ball_self (x:=chartAt Y y y) (A y).positive.2
   exact (read y y c₀ c₁).trans (B.currentRead f y y c₀ c₁).symm
 obtain ⟨W',w's,r'⟩:=the_actual_charged_horizon_density_drift_is_one_smooth_tangent_section_and_is_read_in_every_genuine_angular_chart A Γ gs
 have eq:W=W':=by
   apply originalDriftVectorsWithTheirSameTrueChartReadingCoincide
   intro y
   have h₁:=mem_chart_source Y y
   have h₂:=Metric.mem_ball_self (x:=chartAt Y y y) (A y).positive.2
   exact (read y y h₁ h₂).trans (r' y y h₁ h₂).symm
 have ws:ContMDiff PC (ModelWithCorners.prod PC PC) 1 (fun y=>(⟨y,W y⟩:TangentBundle PC ↥c.val)):=by rw [eq];exact w's.of_le (by simp)
 obtain ⟨pos,dual⟩:=c30rTod5_the_original_charged_screen_is_positive_and_the_same_trial_current_pays_the_intrinsic_dual_identity A B (fun i=>(owns i).1)
 have single(s:ℝ):ContMDiff PC PC ∞ (P s):=Ps.comp (contMDiff_const.prodMk contMDiff_id)
 have push(s:ℝ)(y:↥c.val):mfderiv PC PC (P s) y (W y)=W (P s y):=by
   let h:↥c.val≃ₜ↥c.val:=
     { toFun:=P s,invFun:=P (-s),left_inv:=fun x=>by
         change D.P.eval (-s) (D.P.eval s x)=x;rw [←D.P.add,neg_add_cancel,D.P.zero]
       right_inv:=fun x=>by
         change D.P.eval s (D.P.eval (-s) x)=x;rw [←D.P.add,add_neg_cancel,D.P.zero]
       continuous_toFun:=(single s).continuous,continuous_invFun:=(single (-s)).continuous }
   have iv:Γ∘h=Γ:=funext (invariant s)
   have vr(x:↥c.val)(w:TangentSpace PC x):c30rTod5ChargedIntrinsicScreenGram A x (B.current f x) w=
       (show ℝ from mfderiv PC RModel (Γ∘h) x w)+Γ (h x)*c30rTod5ChargedIntrinsicScreenDrift A x w:=by
     rw [iv,show Γ (h x)=Γ x from invariant s x]
     exact dual f x w
   rw [actual]
   exact c30rTod5_the_true_angle_isometry_and_its_invariant_drift_push_forward_exactly_the_actual_raised_current
     (c30rTod5ChargedIntrinsicScreenGram A) (c30rTod5ChargedIntrinsicScreenDrift A) pos h (single s) (single (-s))
     (preserved s).2 (preserved s).1 Γ gs (B.current f) (B.current f) (dual f) vr y
 have comm(s t:ℝ)(x:↥c.val):P s (Q t x)=Q t (P s x):=
   the_genuine_stationary_angular_map_preserving_the_same_material_velocity_commutes_at_all_times_with_its_true_angular_drift_flow W ws Φ init curve (P s) ((single s).of_le (by simp)) (push s) x t
 have iso(s:ℝ)(x:↥c.val)(v w:TangentSpace PC x):γ (P s x) (mfderiv PC PC (P s) x v) (mfderiv PC PC (P s) x w)=γ x v w:=by
   have h:=(preserved s).2 x v w
   change actualOriginalChargedTangentGram A (D.P.eval s x) (mfderiv PC PC (D.P.eval s) x v) (mfderiv PC PC (D.P.eval s) x w)=actualOriginalChargedTangentGram A x v w
   simpa only [c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical] using h
 have group(s t:ℝ)(x:↥c.val):Q (s+t) x=Q s (Q t x):=by rw [add_comm];exact grp x t s
 have joint:ContMDiff (RModel.prod PC) PC ∞ (fun q:ℝ×↥c.val=>Q q.1 q.2):=sm.comp (contMDiff_snd.prodMk contMDiff_fst)
 obtain ⟨sy,positive,smooth⟩:=each_true_full_angular_chart_of_the_genuine_charged_horizon_reads_the_same_smooth_positive_physical_tangent_Gram_on_its_entire_target A owns Γ gs gp pde
 have wi:=the_complete_flow_of_the_actual_original_charged_density_drift_is_a_genuine_all_time_isometry_of_its_own_physical_angular_metric A owns Γ gs gp pde W Φ read sm init curve grp
 exact ⟨push,comm,the_true_stationary_and_material_angular_motions_of_one_positive_compact_charged_screen_generate_one_effective_physical_circle_or_are_both_stationary
   (Classical.choice (inferInstance:Nonempty ↥c.val)) P Q D.P.zero D.P.add Ps γ (actualOriginalChargedFullRoomGram A)
   iso (fun _ _ _ _ _=>rfl) sy positive smooth init group joint wi comm cycles⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_counted_stationary_action_commutes_with_the_actual_material_flow_of_its_own_stationary_normalized_density_and_generates_at_most_one_effective_axial_circle
