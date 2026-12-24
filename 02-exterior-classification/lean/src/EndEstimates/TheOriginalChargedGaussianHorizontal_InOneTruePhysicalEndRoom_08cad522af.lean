import C30RTod6OneActualChargedGaussianAtEitherOriginalMetricPaysItsFullFixedAlphaHorizonRemainderAndAllNativeAmbientJetsBeforeEitherMaximalGraphIsInserted
import C30RTod6OneChargedPhysicalHorizonControlsEachGenuineErnstPowerAndItsFullFixedAlphaSpatialAndTimeJetBeforeTakingTheMovingGraph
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
/-- The two model fields used in the final horizontal metric are constructed
in one charged Gaussian. Both limits are smooth on the same actual open
buffer and their differences are O(epsilon) there in the true matrix norm. -/
theorem c30rTod6_the_true_zero_time_horizon_matrix_and_its_actual_Ernst_multiplier_are_jointly_read_in_the_same_original_extreme_writer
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
 let ref:=fun (a₁:Fin 3)(u:E)=>originalSharpADMPotentialSlot a₁ (horizon (a.symm (chargedGaussianAngleProjection u)))
 let G₀:=actualCorotatingLimitingMetric A Γ W Φ j₁
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up j₁
 let scalar:=fun y=>(fun b:Fin 8→ℝ=>actualSharpEightD b/actualSharpEightQ b) (originalSharpSpacetimeBookEight 0 0 (actualSharpEndBookOfTrace s₀ G₀ (t 0) ref (Ψ y)))
 let weight:=fun ε y=>(c30rGlobalL Qe s₀ (X₀ ε (Ψ y)))^(2/3:ℝ)
 ∃O:Opens E,z∈O ∧ ContDiffOn ℝ ∞ fixedLimit O ∧ ContDiffOn ℝ ∞ (fun y=>(scalar y)^(2/3:ℝ)) O ∧
 ∃η>0,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈O,
      ‖G ε y-fixedLimit y‖≤C*ε ∧ |weight ε y-(scalar y)^(2/3:ℝ)|≤C*ε:=by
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
 have native:=c30rTod6_each_actual_charged_Gaussian_pays_its_full_fixed_alpha_model_remainder_and_all_ambient_derivatives_for_the_same_chosen_original_parameter
    adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 have weights:=c30rTod6_each_original_Ernst_power_on_one_actual_fixed_alpha_extreme_writer_pays_its_true_model_error_and_all_ambient_derivatives_at_each_original_parameter
    adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 intro s₀ h0 j a p z Ψ X₀ G Jm fixedLimit ref G₀ t scalar weight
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
 obtain ⟨ηs,ηsp,regular⟩:=words j Kraw Kc Ksub
 let rawLim:=originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up j s₀
 have refC(a₁ b₁:Ix4):ContDiffOn ℝ ∞ (fun w=>rawLim w a₁ b₁) Uraw:=by
   obtain ⟨c,cp,good⟩:=regular a₁ b₁ []
   intro w wh
   exact ((good (ηs/2) ⟨half_pos ηsp,half_lt_self ηsp⟩ s₀ h0 w (KU wh)).2.2).contDiffWithinAt
 have ps:ContDiffOn ℝ ∞ Ψ WW:=
    (c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius a Φ (-1) sm aS aiS init grp).2.2.1.mono (fun w hw=>kr (ball_subset_closedBall hw))
 have js(r t:Ix4):ContDiffOn ℝ ∞ (fun y=>Jm y r t) WW:=
    (axisRead r).contDiff.comp_contDiffOn ((ps.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const)
 have limitS(i k:Ix4):ContDiffOn ℝ ∞ (fun y=>fixedLimit y i k) WW:=by
   change ContDiffOn ℝ ∞ (fun y=>((Jm y).transpose*(show Matrix Ix4 Ix4 ℝ from rawLim (Ψ y))*(Jm y)) i k) WW
   simp only [Matrix.mul_apply,Matrix.transpose_apply]
   apply ContDiffOn.sum;intro b _
   apply ContDiffOn.mul _ (js b k)
   apply ContDiffOn.sum;intro c _
   exact (js c i).mul ((refC c b).comp ps φU)
 obtain ⟨O₁,p₁,δ₁,δp₁,jets⟩:=native s₀ h0 j
 obtain ⟨O₂,p₂,δ₂,δp₂,alpha⟩:=weights s₀ h0 j
 let O:Opens E:=⟨WW,isOpen_ball⟩⊓(O₁⊓O₂)
 have Osub:(O:Set E)⊆WW:=fun _ h=>h.1
 obtain ⟨b,bp,bd⟩:=(alpha (2/3:ℝ)).2.2 0
 choose C Cp prices using jets 0
 let C₀:=∑i:Ix4,∑j:Ix4,C i j
 have ge(i j:Ix4):C i j≤C₀:=(Finset.single_le_sum (fun a _=>Cp i a) (Finset.mem_univ j)).trans
   (Finset.single_le_sum (fun z _=>Finset.sum_nonneg (fun k _=>Cp z k)) (Finset.mem_univ i))
 refine ⟨O,⟨mem_ball_self rp,p₁,p₂⟩,contDiffOn_pi.mpr (fun i=>contDiffOn_pi.mpr (fun k=>(limitS i k).mono Osub)),
     (alpha (2/3:ℝ)).2.1.mono (fun y h=>h.2.2),min δ₁ δ₂,lt_min δp₁ δp₂,max C₀ b,le_max_of_le_right bp,?_⟩
 intro ε he y hy
 have e₁:ε∈Ioo (0:ℝ) δ₁:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
 have e₂:ε∈Ioo (0:ℝ) δ₂:=⟨he.1,he.2.trans_le (min_le_right _ _)⟩
 constructor
 · apply (Matrix.norm_le_iff (mul_nonneg (le_max_of_le_right bp) he.1.le)).2
   intro i k
   have one:= (prices i k ε e₁ y hy.2.1).1
   rw [norm_iteratedFDeriv_zero] at one
   exact one.trans (mul_le_mul_of_nonneg_right ((ge i k).trans (le_max_left _ _)) he.1.le)
 · have one:= (bd ε e₂ y hy.2.2).1
   rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at one
   exact one.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.1.le)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_zero_time_horizon_matrix_and_its_actual_Ernst_multiplier_are_jointly_read_in_the_same_original_extreme_writer
