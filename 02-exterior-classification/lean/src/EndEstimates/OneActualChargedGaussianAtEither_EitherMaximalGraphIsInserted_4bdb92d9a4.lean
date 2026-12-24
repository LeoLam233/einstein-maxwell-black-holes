import C30RTod6OneOriginalChargedGaussianSuppliesTheSamePhysicalHorizonReadersAndAllMetricJetsOfItsOwnUncutExtremeMeasurementHead
import C30RTod6TheSameChargedExtremeHorizonPaysTheTrueErnstScaleOfItsPhysicalHorizontalMetricAndLapseInEverySpacetimeJet
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
open MeasureTheory Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
open Metric TopologicalSpace
set_option maxRecDepth 8192 in
theorem c30rTod6_each_actual_charged_Gaussian_pays_its_full_fixed_alpha_model_remainder_and_all_ambient_derivatives_for_the_same_chosen_original_parameter
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
 (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 letI : IsManifold PC ∞ ↥c.val := model.2.1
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

 ∀(J₀:ℝ→↥c.val→M)(horizon:↥c.val→V₃),
 (∀ᶠ s:ℝ in atTop,∀y,J₀ s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))→
 (∀y,Tendsto (fun s:ℝ=>let m:=J₀ s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)))→
 ∀s₀∈Icc (0:ℝ) 1,∀j₁:↥c.val,
 let a:=chartAt Y j₁
 let p:=c30rTod5ExtremeRatioOneSpatialFoot (a j₁)
 let z:=actualAxisRepack.symm (0,p)
 let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
 let X₀:=originalChargedScaledCorotatingEvent j j₁ Γ Φ
 let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X₀ ε∘Ψ) (c30rGlobalSharpTensor Qe s₀)
 let Jm:E→Matrix Ix4 Ix4 ℝ:=fun y i k=>fderiv ℝ Ψ y (eAxis k) i
 let fixedLimit:E→Matrix Ix4 Ix4 ℝ:=fun y=>(Jm y).transpose*(show Matrix Ix4 Ix4 ℝ from originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up j₁ s₀ (Ψ y))*(Jm y)
 ∃O:Opens E,z∈O ∧ ∃δ>0,∀n:ℕ,∀a b:Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) δ,∀q∈O,
  ‖iteratedFDeriv ℝ n (fun y=>G ε y a b - fixedLimit y a b) q‖≤C*ε ∧
  ‖iteratedFDeriv ℝ n (fun y=>G ε y a b) q‖≤C:=by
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
 intro Q J A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 let Jactual:=fun (s:ℝ)(y:↥c.val)=>J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))
 have transfer(y:↥c.val):Tendsto (fun s:ℝ=>let m:=Jactual s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)):=by
   apply (trace y).congr'
   filter_upwards [clocked] with s hs
   rw [hs y]
 obtain ⟨hs,_,potI,words⟩:=the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static Jactual horizon (fun _ _=>rfl) transfer
 have allJets:=c30rTod6_the_whole_original_corotating_extreme_metric_remainder_is_linearly_small_in_every_true_frechet_jet_on_each_material_annulus_uniform_in_time_and_closed_parameter
   adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 have rawPrice:=c30rTod5_the_same_charged_corotating_gaussian_metric_and_actual_three_zero_traces_pay_the_extreme_raw_clock_and_full_two_jet_before_any_parameter_scale_or_graph_is_chosen
   adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 intro s₀ h0 j a p z Ψ X₀ G Jm fixedLimit
 have ai:j∈a.source:=mem_chart_source Y j
 have aS:ContMDiffOn PC PC ∞ a a.source:=contMDiffOn_chart (I:=PC) (n:=∞) (x:=j)
 have aiS:ContMDiffOn PC PC ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=j)
 let ρ:=(A j).d/2
 have ρp:0<ρ:=half_pos (A j).positive.2
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let Uraw:=π ⁻¹' (Ioo (1/2:ℝ) 2×ˢball (a j) ρ)
 let Kraw:=Icc (1/2:ℝ) 2×ˢclosedBall (a j) ρ
 have Uo:IsOpen Uraw:=(isOpen_Ioo.prod isOpen_ball).preimage π.continuous
 have Kc:IsCompact Kraw:=isCompact_Icc.prod (isCompact_closedBall _ _)
 have Ksub:Kraw⊆Ioi (0:ℝ)×ˢball (a j) (A j).d:=by
   intro w h
   exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1.1,closedBall_subset_ball (half_lt_self (A j).positive.2) h.2⟩
 have KU:Uraw⊆π ⁻¹' Kraw:=fun z h=>⟨Ioo_subset_Icc_self h.1,ball_subset_closedBall h.2⟩
 obtain ⟨r,rp,kr,Kpc,Lc,LU,φU,pW,_,_⟩:=c30rTod5_each_true_extreme_fixed_alpha_zero_event_in_its_original_receiving_angle_owns_one_compact_four_room_and_its_actual_raw_image a Φ sm aS aiS init grp j ai ρ ρp
 let L:=Ψ '' closedBall z r
 let WW:=ball z r
 let KK:=closedBall z (r/2)
 have it:KK⊆WW:=closedBall_subset_ball (half_lt_self rp)
 have into:MapsTo Ψ KK L:=fun q hq=>mem_image_of_mem _ (closedBall_subset_closedBall (half_le_self rp.le) hq)
 obtain ⟨ηd,ηdp,ν,νp,l₁,l₁p,m,mp,Z,Zp,rawData⟩:=rawPrice j Kraw Kc Ksub
 obtain ⟨ηj,ηjp,slopePrice⟩:=allJets j Kraw Kc Ksub
 obtain ⟨ηs,ηsp,regular⟩:=words j Kraw Kc Ksub
 let δ:=min 1 (min ηj ηd)
 have δp:0<δ:=lt_min one_pos (lt_min ηjp ηdp)
 let Id:=Ioo (0:ℝ) δ
 have id1(t:Id):t.val≤1:=t.property.2.le.trans (min_le_left _ _)
 have idJ(t:Id):t.val∈Ioo (0:ℝ) ηj:=⟨t.property.1,t.property.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
 have idD(t:Id):t.val∈Ioo (0:ℝ) ηd:=⟨t.property.1,t.property.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
 let rawG:=fun (t:Id) => restMassActualNativeSpacetimeTensorPull (X₀ t.val) (c30rGlobalSharpTensor Qe s₀)
 let rawLim:=originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up j s₀
 have refC(a₁ b₁:Ix4):ContDiffOn ℝ ∞ (fun w=>rawLim w a₁ b₁) Uraw:=by
   obtain ⟨c,cp,good⟩:=regular a₁ b₁ []
   intro w wh
   exact ((good (ηs/2) ⟨half_pos ηsp,half_lt_self ηsp⟩ s₀ h0 w (KU wh)).2.2).contDiffWithinAt
 have written(t:Id)(a₁ b₁:Ix4):ContDiffOn ℝ ∞ (fun w=>rawG t w a₁ b₁) Uraw:=by
   intro w wh
   exact ((rawData t.val (idD t) s₀ h0 w (KU wh)).2.2.2 a₁ b₁).1.contDiffWithinAt
 have unit(t:Id)(w:E)(wh:w∈Uraw):IsUnit (rawG t w).det:=
   isUnit_iff_ne_zero.mpr (((rawData t.val (idD t) s₀ h0 w (KU wh)).1.trans_lt (neg_lt_zero.mpr νp)).ne)
 have absolute(a₁ b₁:Ix4)(k:ℕ):∃C≥0,∀t:Id,∀w∈L,‖iteratedFDeriv ℝ k (fun y=>rawG t y a₁ b₁) w‖≤C:=by
   obtain ⟨a,ap,err⟩:=slopePrice a₁ b₁ k
   obtain ⟨c,hc⟩:=Lc.bddAbove_image ((ContinuousOn.continuousOn_iteratedFDeriv (refC a₁ b₁) Uo (by simp : (k:ℕ∞ω)≤∞)).norm.mono LU)
   refine ⟨a+max 0 c,add_nonneg ap (le_max_left _ _),?_⟩
   intro t w wh
   let u₁:=fun y=>rawG t y a₁ b₁
   let u₂:=fun y=>rawLim y a₁ b₁
   have reg₁:ContDiffAt ℝ k u₁ w:=((written t a₁ b₁).contDiffAt (Uo.mem_nhds (LU wh))).of_le (by simp)
   have reg₂:ContDiffAt ℝ k u₂ w:=((refC a₁ b₁).contDiffAt (Uo.mem_nhds (LU wh))).of_le (by simp)
   have residual:‖iteratedFDeriv ℝ k (u₁-u₂) w‖≤a*t.val:=err t.val (idJ t) s₀ h0 w (KU (LU wh))
   rw [iteratedFDeriv_sub_apply reg₁ reg₂] at residual
   calc
     _=‖(iteratedFDeriv ℝ k u₁ w-iteratedFDeriv ℝ k u₂ w)+iteratedFDeriv ℝ k u₂ w‖:=by rw [sub_add_cancel]
     _≤_:= (norm_add_le _ _).trans (add_le_add (residual.trans (mul_le_of_le_one_right ap (id1 t))) ((hc (mem_image_of_mem _ wh)).trans (le_max_right _ _)))
 have native:=c30rTod6_the_real_fixed_alpha_change_preserves_the_full_linear_extreme_metric_remainder_in_every_order_in_its_own_yet_unrescaled_angular_room
    (fun _:Id=>c30rGlobalSharpTensor Qe s₀) (fun t:Id=>X₀ t.val) (fun _ _=>0)
    a Φ (-1) sm aS aiS init grp WW Uraw KK L isOpen_ball Uo (isCompact_closedBall _ _) it (fun w hw=>kr (ball_subset_closedBall hw))
    (fun _=>1) (fun _=>zero_le_one) φU into
    (fun t a₁ b₁=>by simpa only [Matrix.zero_apply,sub_zero] using written t a₁ b₁) unit
    (fun a₁ b₁ k=>by simpa only [Matrix.zero_apply,sub_zero,mul_one] using absolute a₁ b₁ k)
 have original:=c30rTod6_the_real_fixed_alpha_change_preserves_the_full_linear_extreme_metric_remainder_in_every_order_in_its_own_yet_unrescaled_angular_room
    (fun _:Id=>c30rGlobalSharpTensor Qe s₀) (fun t:Id=>X₀ t.val) (fun _=>rawLim)
    a Φ (-1) sm aS aiS init grp WW Uraw KK L isOpen_ball Uo (isCompact_closedBall _ _) it (fun w hw=>kr (ball_subset_closedBall hw))
    Subtype.val (fun t=>t.property.1.le) φU into
    (fun t i j=>(written t i j).sub (refC i j)) unit
    (fun i k n=>by obtain ⟨C,Cp,pr⟩:=slopePrice i k n;exact ⟨C,Cp,fun t w wh=>pr t.val (idJ t) s₀ h0 w (KU (LU wh))⟩)
 refine ⟨⟨ball z (r/2),isOpen_ball⟩,mem_ball_self (half_pos rp),δ,δp,?_⟩
 intro k a₁ b₁
 obtain ⟨C,Cp,price⟩:=original a₁ b₁ k
 obtain ⟨D,Dp,rough⟩:=native a₁ b₁ k
 refine ⟨max C D,le_max_of_le_left Cp,?_⟩
 intro ε he w wh
 have p₁:=price (⟨ε,he⟩:Id) w (ball_subset_closedBall wh)
 have p₂:=rough (⟨ε,he⟩:Id) w (ball_subset_closedBall wh)
 have hp₁ : ‖iteratedFDeriv ℝ k (fun y=>G ε y a₁ b₁ - fixedLimit y a₁ b₁) w‖≤C*ε:=by
   simpa only [G,fixedLimit,Jm,Ψ,rawLim] using p₁
 refine ⟨hp₁.trans (mul_le_mul_of_nonneg_right (le_max_left C D) he.1.le),?_⟩
 have rb:‖iteratedFDeriv ℝ k (fun y=>G ε y a₁ b₁) w‖≤D:=by
   simpa only [Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,sub_zero,mul_one] using p₂
 exact rb.trans (le_max_right C D)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_actual_charged_Gaussian_pays_its_full_fixed_alpha_model_remainder_and_all_ambient_derivatives_for_the_same_chosen_original_parameter
