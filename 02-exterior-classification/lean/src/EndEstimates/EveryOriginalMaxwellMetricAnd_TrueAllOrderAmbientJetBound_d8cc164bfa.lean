import C30RSeatEndsTheSameGenuineExtremeSpacetimeEndPaysJointAllWordBoundsAndUniformLinearErrorsForItsOriginalMetricVelocityAndThreeArbitrarilyIndexedPhysicalADMReadingsOnEveryTrueAngularAnnulusR2
import C30RSeatEndsEveryActualExtremeEndOfTheOriginalClassificationCarriesOneUniformFourAxisBoundForItsUnrotatedMetricFaradayHodgeAndBothMarkedCorrectedKomarFormsAtAllScalesAndEveryRealTimeOfEachTrueCorotatingRatioAnnulusR3
import C30RSeatEndsTheSameSmoothSpatialHorizonTraceAndItsOriginalAllWordErrorsSupplyUniformControlOfEveryActualAndLimitingJetOnTheEntireNoncompactTimeCylinderR3
import C30RSeatEndsTheFourMetricStationaryVelocityAndErnstReadingsOnOnePhysicalAnnulusPreserveEveryOriginalSpacetimeJetWhenGroupedInTheSameFiniteFieldVector
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
/-- All genuine, unnormalised physical components at the same charged mark.
Only derivatives in the original four spacetime coordinates enter. -/
def C30RTod6RawChargedFieldJetsOn (K O:Set E)(η:ℝ)(f:ℝ→E→ℝ):Prop :=
 (∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (f ε) O) ∧
 ∀n:ℕ,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀x∈K,‖iteratedFDeriv ℝ n (f ε) x‖≤C

private theorem wordAtOP (f:E→ℝ) (n:ℕ) (x:E)
    (hs:ContDiffAt ℝ (n:ℕ∞ω) f x) (j:Fin n→Ix4):
    iteratedFDeriv ℝ n f x (fun k=>eAxis (j k))=gncActualOrdinaryWord (List.ofFn j) f x:=by
  induction n generalizing x with
  | zero => rw [iteratedFDeriv_zero_apply,List.ofFn_zero]; rfl
  | succ n ih =>
    have smoothN:ContDiffAt ℝ (n:ℕ∞ω) f x:=hs.of_le (by exact_mod_cast Nat.le_succ n)
    have funEq:(fun y=>iteratedFDeriv ℝ n f y (fun k=>eAxis (j k.succ))) =ᶠ[𝓝 x]
        gncActualOrdinaryWord (List.ofFn (fun k:Fin n=>j k.succ)) f:=
      (smoothN.eventually (by simp)).mono (fun y hy=>ih y hy (fun k=>j k.succ))
    have dif : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x:=
      hs.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    calc
      _ = fderiv ℝ (fun y=>iteratedFDeriv ℝ n f y (fun k=>eAxis (j k.succ))) x (eAxis (j 0)) :=
        dif.iteratedFDeriv_succ_apply_left' (m:=fun k=>eAxis (j k))
      _ = fderiv ℝ (gncActualOrdinaryWord (List.ofFn (fun k:Fin n=>j k.succ)) f) x (eAxis (j 0)) :=
        congrArg (fun L:E→L[ℝ]ℝ=>L (eAxis (j 0))) funEq.fderiv_eq
      _ = _ := by rw [List.ofFn_succ];rfl

/-- The true tensor norm of a fixed jet is controlled by its actual multilinear
basis evaluations. The price is the finite sum of their constants; there is no
uniformity assumption in the order. -/
private theorem sumSlotsOP (n:ℕ)(A:ContinuousMultilinearMap ℝ (fun _:Fin n=>E) ℝ)
    (C:(Fin n→Ix4)→ℝ)(c₀:∀k,0≤C k)(ε:ℝ)(ep:0≤ε)
    (paid:∀k:Fin n→Ix4,‖A (fun i=>eAxis (k i))‖≤C k*ε):
    ‖A‖≤(∑k,C k)*ε:=by
  classical
  refine A.opNorm_le_bound (mul_nonneg (Finset.sum_nonneg (fun k _=>c₀ k)) ep) ?_
  intro v
  have expand:A v=∑r:Fin n→Ix4,(∏i:Fin n,(v i) (r i)) • A (fun i=>eAxis (r i)):=by
    calc
      _=A (fun i=>∑j:Ix4,(v i) j • eAxis j):=congrArg (fun q=>A q) (funext (fun i=>(sum_smul_eAxis (v i)).symm))
      _=∑r:Fin n→Ix4,A (fun i=>(v i) (r i) • eAxis (r i)):=A.map_sum (fun i (j:Ix4)=>(v i) j • eAxis j)
      _=_:=Finset.sum_congr rfl (fun r _=>A.map_smul_univ (fun i=>(v i) (r i)) (fun i=>eAxis (r i)))
  let V:=∏i:Fin n,‖v i‖
  have est(r:Fin n→Ix4):‖∏i:Fin n,(v i) (r i)‖≤V:=by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _=>norm_nonneg _) (fun i _=>PiLp.norm_apply_le (v i) (r i))
  rw [expand]
  calc
    _≤∑r:Fin n→Ix4,‖(∏i:Fin n,(v i) (r i)) • A (fun i=>eAxis (r i))‖:=norm_sum_le _ _
    _≤∑r:Fin n→Ix4,(C r*ε)*V:=Finset.sum_le_sum (fun r _=>by
      rw [norm_smul,mul_comm _ V]
      exact mul_le_mul (est r) (paid r) (norm_nonneg _) (Finset.prod_nonneg (fun i _=>norm_nonneg _)))
    _=_:=by rw [←Finset.sum_mul,←Finset.sum_mul]
set_option maxRecDepth 8192 in
theorem c30rTod6_the_original_charged_Gaussian_has_jointly_bounded_native_jets_of_its_true_Faraday_metric_Killing_column_and_three_original_ADM_potentials
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ→

 ∀(i:↥c.val)(K:Set E),IsCompact K→(∀z∈K,
    0<axisRead 1 z ∧ chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d)→
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let g:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
 let F:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.F
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up i
 let v:=fun (m:Fin 3) ε z=>originalSharpADMPotentialSlot m (adm.electric (X ε z),adm.magnetic (X ε z),adm.twist (X ε z))
 ∃η>0,∃O:Set E,IsOpen O ∧ K⊆O ∧
  (∀ε∈Ioo (0:ℝ) η,ContMDiffOn STModel STModel ∞ (X ε) O ∧ MapsTo (X ε) O H.outside ∧
    ∀z∈O,mfderiv STModel STModel (X ε) z (t ε z)=H.T (X ε z)) ∧
  (∀i₁ j₁:Ix4,C30RTod6RawChargedFieldJetsOn K O η (fun ε z=>g ε z i₁ j₁)) ∧
  (∀i₁ j₁:Ix4,C30RTod6RawChargedFieldJetsOn K O η (fun ε z=>F ε z i₁ j₁)) ∧
  (∀i₁:Ix4,C30RTod6RawChargedFieldJetsOn K O η (fun ε z=>t ε z i₁)) ∧
  ∀m,C30RTod6RawChargedFieldJetsOn K O η (v m):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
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
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static i K kc pos X g F t v
 let k:=chartAt Y i
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let S:=π '' K
 have Sc:IsCompact S:=kc.image π.continuous
 have proj:S⊆Ioi (0:ℝ)×ˢMetric.ball (k i) (A i).d:=by rintro _ ⟨z,zK,rfl⟩;exact pos z zK
 have kS:K⊆π ⁻¹' S:=fun z hz=>mem_image_of_mem π hz
 have room:Metric.ball (k i) (A i).d⊆k.target:=fun _ h=>(A i).sub ((A i).ball (Metric.ball_subset_closedBall h))
 obtain ⟨hor,_,_,_,joint⟩:=
   the_same_genuine_extreme_physical_writer_and_its_three_original_ADM_primitive_fields_pay_uniform_joint_word_bounds_and_linear_errors_on_every_compact_spatial_annulus_at_all_times
    adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static
 obtain ⟨δ,δp,O,oo,ko,material,Gs,Ts,vs⟩:=joint i S Sc proj
 let chartRoom:= (axisRead 1) ⁻¹' Ioi (0:ℝ) ∩ chargedGaussianAngleProjection ⁻¹' k.target
 have cr:IsOpen chartRoom:=(isOpen_Ioi.preimage (axisRead 1).continuous).inter (k.open_target.preimage chargedGaussianAngleProjection.continuous)
 let U:=O∩chartRoom
 have uo:IsOpen U:=oo.inter cr
 have ku:K⊆U:=fun z hz=>⟨ko (kS hz),(pos z hz).1,room (pos z hz).2⟩
 let M₀:=actualCorotatingLimitingFaraday A Γ Φ i
 choose width wp wle receiver using fun θ=>
  the_same_actual_counted_charged_gaussian_writer_supplies_both_physical_fields_and_every_compact_four_dimensional_subroom_to_its_moving_angular_receiver R c up T tp D ch u V N model θ (A θ) (owns θ).2
 have modS(a b:Ix4):ContDiffOn ℝ ∞ (fun z=>M₀ z a b) chartRoom:=by
   intro z hz
   obtain ⟨θ,big,bp,U₁,o₁,p₁,smooth,maps,live⟩:=
    an_arbitrary_actual_phase_and_positive_launch_point_has_a_genuine_smooth_receiving_gaussian_room_with_a_finite_ratio_bound_and_its_own_original_angle_width A width wp Γ gs W Φ sm ic i ((0:ℝ),z) hz.1 hz.2
   let pair:E→ℝ×E:=fun z=>(0,z)
   let U₂:=pair ⁻¹' U₁
   have po:Continuous pair:=continuous_const.prodMk continuous_id
   have o₂:IsOpen U₂:=o₁.preimage po
   have ps:ContDiff ℝ ∞ pair:=contDiff_const.prodMk contDiff_id
   let V₁:=originalChargedGaussianWrittenRoom big (Metric.ball (chartAt Y θ θ) (width θ))
   let Ξ:=fun y:E=>actualChargedCorotatingReceiver i θ Γ Φ (pair y)
   obtain ⟨_,_,raw⟩:=receiver θ big bp
   have ff:=actual_coordinatePull_smoothOn (A θ).A.field Ξ U₂ V₁ o₂ (smooth.comp ps.contDiffOn (fun _ h=>h)) (fun _ h=>maps h) (raw true).2.1 a b
   have matchF:EqOn (fun y=>M₀ y a b) (fun y=>actualCoordinatePull Ξ (A θ).A.field y a b) U₂:=by
     intro y hy
     have r:=live (pair y) hy
     have eq:=(the_true_limiting_metric_and_Faraday_tensor_of_the_actual_corotating_launch_annulus_are_the_same_in_every_bounded_phase_and_its_own_genuine_receiving_angle_room A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso i θ 0 y r.1 r.2.1 r.2.2.1 (Metric.ball_subset_ball (wle θ) r.2.2.2)).2
     exact (congrFun (congrFun eq a) b).symm
   exact ((ff.congr matchF).contDiffAt (o₂.mem_nhds p₁)).contDiffWithinAt
 obtain ⟨η,ηp,errors⟩:=the_original_metric_and_Faraday_form_of_the_same_counted_extreme_end_converge_at_linear_rate_in_every_four_dimensional_jet_to_their_actual_normalized_corotating_model_on_each_fixed_annulus
   R c up T tp D ch u V N model A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per i K kc (fun z hz=>⟨(pos z hz).1,room (pos z hz).2⟩) true
 let d:=min δ (min η 1)
 have dp:0<d:=lt_min δp (lt_min ηp zero_lt_one)
 have dδ{ε:ℝ}(he:ε∈Ioo (0:ℝ) d):ε∈Ioo (0:ℝ) δ:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
 have dη{ε:ℝ}(he:ε∈Ioo (0:ℝ) d):ε∈Ioo (0:ℝ) η:=⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
 have e1{ε:ℝ}(he:ε∈Ioo (0:ℝ) d):ε≤1:=he.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
 have fromPaid (g₁:ℝ→E→ℝ)(h₁:E→ℝ)(paid:OriginalPhysicalSharpJetOnRoom (π ⁻¹' S) O δ g₁ h₁): C30RTod6RawChargedFieldJetsOn K U d g₁:=by
   refine ⟨fun ε ep=>(paid.1 ε (dδ ep)).mono inter_subset_left,?_⟩
   intro n
   have word(r:Fin n→Ix4):∃b≥0,∀ε∈Ioo (0:ℝ) d,∀z∈K,|gncActualOrdinaryWord (List.ofFn r) (g₁ ε) z|≤b:=by
      obtain ⟨b,bp,_,_,ls⟩:=paid.2.2 (List.ofFn r)
      refine ⟨b,bp,?_⟩
      intro ε ep z hz
      have atZ:=(ls (⟨ε,dδ ep⟩:↥(Ioo (0:ℝ) δ)) z (kS hz)).1
      simpa only [original_sharp_scalar_annular_vector_word_is_its_true_four_column_word,Real.norm_eq_abs] using atZ
   choose b bp price using word
   refine ⟨∑r,b r,Finset.sum_nonneg (fun r _=>bp r),?_⟩
   intro ε ep z hz
   have ds:=((paid.1 ε (dδ ep)).contDiffAt (oo.mem_nhds (ko (kS hz)))).of_le (by simp : (n:ℕ∞ω)≤∞)
   apply (show ‖iteratedFDeriv ℝ n (g₁ ε) z‖≤(∑r,b r)*1 from ?_).trans_eq (mul_one _)
   apply sumSlotsOP n _ b bp 1 zero_le_one
   intro r
   rw [Real.norm_eq_abs,wordAtOP _ n z ds r,mul_one]
   exact price r ε ep z hz
 refine ⟨d,dp,U,uo,ku,?_,fun a b=>fromPaid _ _ (Gs a b),?_,fun a=>fromPaid _ _ (Ts a),fun m=>fromPaid _ _ (vs m)⟩
 · intro ε ep
   obtain ⟨xs,doc,push⟩:=material ε (dδ ep)
   exact ⟨xs.mono inter_subset_left,doc.mono_left inter_subset_left,fun z hz=>push z hz.1⟩
 · intro a b
   let f:=fun ε z=>F ε z a b
   let h:=fun z=>M₀ z a b
   have fs(ε:ℝ)(ep:ε∈Ioo (0:ℝ) d):ContDiffOn ℝ ∞ (f ε) U:=
     (rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (X ε) H.F H.F_smooth O oo (material ε (dδ ep)).1 a b).mono inter_subset_left
   have hs:ContDiffOn ℝ ∞ h U:=(modS a b).mono inter_subset_right
   refine ⟨fs,?_⟩
   intro n
   obtain ⟨m,hm⟩:=kc.bddAbove_image (((ContinuousOn.continuousOn_iteratedFDeriv hs uo (by simp : (n:ℕ∞ω)≤∞)).norm).mono ku)
   have words(r:Fin n→Ix4):∃C≥0,∀ε∈Ioo (0:ℝ) d,∀z∈K,|gncActualOrdinaryWord (List.ofFn r) (fun y=>f ε y-h y) z|≤C*ε:=by
     obtain ⟨C,Cp,pay⟩:=errors a b (List.ofFn r)
     exact ⟨C,Cp,fun ε ep z hz=>pay ε (dη ep) z hz⟩
   choose C Cp bound using words
   let V:=∑r,C r
   have Vp:0≤V:=Finset.sum_nonneg (fun r _=>Cp r)
   refine ⟨V+max 0 m,add_nonneg Vp (le_max_left _ _),?_⟩
   intro ε ep z hz
   have xU:=ku hz
   have fsm:ContDiffAt ℝ (n:ℕ∞ω) (f ε) z:=((fs ε ep).contDiffAt (uo.mem_nhds xU)).of_le (by simp)
   have hsm:ContDiffAt ℝ (n:ℕ∞ω) h z:=(hs.contDiffAt (uo.mem_nhds xU)).of_le (by simp)
   have est:‖iteratedFDeriv ℝ n (fun y=>f ε y-h y) z‖≤V*ε:=by
      apply sumSlotsOP n _ C Cp ε ep.1.le
      intro r
      rw [Real.norm_eq_abs,wordAtOP _ n z (fsm.sub hsm) r]
      exact bound r ε ep z hz
   change ‖iteratedFDeriv ℝ n (f ε) z‖≤_
   change ‖iteratedFDeriv ℝ n ((f ε)-h) z‖≤_ at est
   rw [iteratedFDeriv_sub_apply fsm hsm] at est
   have m₀:= (hm (mem_image_of_mem _ hz)).trans (le_max_right 0 m)
   exact (norm_le_norm_sub_add _ _).trans (add_le_add (est.trans ((mul_le_mul_of_nonneg_left (e1 ep) Vp).trans_eq (mul_one _))) m₀)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_charged_Gaussian_has_jointly_bounded_native_jets_of_its_true_Faraday_metric_Killing_column_and_three_original_ADM_potentials
