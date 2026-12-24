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


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
def originalSharpADMPotentialSlot (k:Fin 3):V₃→L[ℝ]ℝ:=
 ![ContinuousLinearMap.fst ℝ ℝ Y,(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Y),
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Y)] k

def OriginalPhysicalSharpJetOnRoom (K O:Set E)(d:ℝ)(f:ℝ→E→ℝ)(h:E→ℝ):Prop:=
 (∀ε∈Ioo (0:ℝ) d,ContDiffOn ℝ ∞ (f ε) O) ∧ ContDiffOn ℝ ∞ h O ∧
 OriginalSharpAnnularJetControl K (fun p:↥(Ioo (0:ℝ) d)=>p.val) (fun p=>f p.val) (fun _=>h)

def originalSharpCorotatingWrittenVelocity {C:Type*}[TopologicalSpace C][ChartedSpace Y C]
 (P:ℝ→C→C)(up:Bool)(i:C)(ε:ℝ)(z:E):E:=
 let e:=chartAt Y i
 let plane:=fun w:ℝ×Y=>e (P (orientedStationaryTime up w.1) (e.symm w.2))
 let gen:=fderiv ℝ plane (0,chargedGaussianAngleProjection z) (1,0)
 (ε*orientedStationaryTime up 1) • eAxis 0+gen.1 • eAxis 2+gen.2 • eAxis 3

theorem the_same_genuine_extreme_physical_writer_and_its_three_original_ADM_primitive_fields_pay_uniform_joint_word_bounds_and_linear_errors_on_every_compact_spatial_annulus_at_all_times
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

 ∃horizon:↥c.val→V₃,ContMDiff PC 𝓘(ℝ,V₃) ∞ horizon ∧ (∀s y,horizon (D.P.eval s y)=horizon y) ∧ (∀s y,horizon (Φ (y,s))=horizon y) ∧
 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→
 let π: E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
 let G₀:=actualCorotatingLimitingMetric A Γ W Φ i
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up i
 let read:=fun m:M=>(adm.electric m,adm.magnetic m,adm.twist m)
 let pot:=fun (k:Fin 3) ε z=>originalSharpADMPotentialSlot k (read (X ε z))
 let ref:=fun (k:Fin 3)(z:E)=>originalSharpADMPotentialSlot k (horizon ((chartAt Y i).symm (chargedGaussianAngleProjection z)))
 ∃δ>0,∃O:Set E,IsOpen O ∧ π ⁻¹' K⊆O ∧
 (∀ε∈Ioo (0:ℝ) δ,ContMDiffOn STModel STModel ∞ (X ε) O ∧ MapsTo (X ε) O H.outside ∧
    ∀z∈O,mfderiv STModel STModel (X ε) z (t ε z)=H.T (X ε z)) ∧
 (∀a b,OriginalPhysicalSharpJetOnRoom (π ⁻¹' K) O δ (fun ε z=>G ε z a b) (fun z=>G₀ z a b)) ∧
 (∀a,OriginalPhysicalSharpJetOnRoom (π ⁻¹' K) O δ (fun ε z=>t ε z a) (fun z=>t 0 z a)) ∧
 ∀k,OriginalPhysicalSharpJetOnRoom (π ⁻¹' K) O δ (pot k) (ref k):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static
 obtain ⟨_,_,_,_,g,signed,_,_,_,tinv,winv,rho⟩:=the_three_original_ADM_gauged_electric_magnetic_and_twist_potentials_have_uniform_linear_jet_errors_on_all_true_times_of_the_same_normalized_corotating_annulus adm R c D up T ch u V N model period cycles A owns Γ gs gp pde station W Φ read sm init ic grp inv per
 let horizon:=fun y:↥c.val=>g (0,0,y)
 have hor:ContMDiff PC 𝓘(ℝ,V₃) ∞ horizon:=signed.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
 refine ⟨horizon,hor,tinv,winv,?_⟩
 intro i K kc foot π X G G₀ t fields pot ref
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
 let e:=chartAt Y i
 let β:=chargedGaussianAngleProjection
 let room:=Metric.ball (e i) (A i).d
 have ek:room⊆e.target:=fun y hy=>(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have good:K⊆Ioi (0:ℝ)×ˢe.target:=fun z hz=>⟨(foot hz).1,ek (foot hz).2⟩
 obtain ⟨m,hm⟩:=(kc.image (continuous_fst : Continuous (fun a:ℝ×Y=>a.1))).bddAbove
 let B:=max m 1+1
 have bp:0<B:=by dsimp only [B];have k:=le_max_right m 1;linarith
 let U:=(Ioo (0:ℝ) B)×ˢroom
 have ku:K⊆U:=fun z hz=>⟨⟨(foot hz).1,((hm (mem_image_of_mem Prod.fst hz)).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩,(foot hz).2⟩
 have uo:IsOpen U:=isOpen_Ioo.prod Metric.isOpen_ball
 let Omax:=((axisRead 1) ⁻¹' Ioo (0:ℝ) B) ∩ β ⁻¹' e.target
 have oom:IsOpen Omax:=(isOpen_Ioo.preimage (axisRead 1).continuous).inter (e.open_target.preimage β.continuous)
 have uO:π ⁻¹' U ⊆Omax:=fun z hz=>⟨hz.1,ek hz.2⟩
 have kO:π ⁻¹' K ⊆Omax:=fun z hz=>uO (ku hz)
 let plane:=fun w:ℝ×Y=>e (D.P.eval (orientedStationaryTime up w.1) (e.symm w.2))
 let gen:=fun z:Y=>fderiv ℝ plane (0,z) (1,0)
 let V₀:=fun (ε:ℝ)(z:E)=>(ε*orientedStationaryTime up 1) • eAxis 0+(gen (β z)).1 • eAxis 2+(gen (β z)).2 • eAxis 3
 obtain ⟨ηv,vp,r⟩:=each_actual_normalized_corotating_spacetime_writer_is_smooth_inside_the_original_exterior_and_its_own_scaled_generator_maps_to_the_original_Killing_field_on_an_entire_positive_time_cylinder R c up T D ch u V N model A Γ Φ gs gp sm station comm B bp
 obtain ⟨vs,vdata⟩:=r i

 let O:=π ⁻¹' U
 have oo:IsOpen O:=uo.preimage π.continuous
 have sk:π ⁻¹' K⊆O:=fun _ h=>ku h
 have tiny:U⊆Ioi (0:ℝ)×ˢroom:=fun _ h=>⟨h.1.1,h.2⟩
 obtain ⟨h,hc,he,hn⟩:=the_true_corotating_limiting_four_metric_is_a_single_smooth_function_of_its_same_spatial_ratio_and_launch_angle_everywhere_in_that_positive_native_room A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i
 obtain ⟨ηg,eg,ge⟩:=both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus R c up period T tp D ch u V N model A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per i K kc good false
 obtain ⟨ηp,ep,pe⟩:=rho i K kc good
 let δ:=min ηv (min ηg (min ηp 1))
 have dp:0<δ:=lt_min vp (lt_min eg (lt_min ep zero_lt_one))
 have dv:δ≤ηv:=min_le_left _ _
 have dg:δ≤ηg:=(min_le_right _ _).trans (min_le_left _ _)
 have dle:δ≤min ηp 1:=(min_le_right _ _).trans (min_le_right _ _)
 have de:δ≤ηp:=dle.trans (min_le_left _ _)
 let Param:=↥(Ioo (0:ℝ) δ)
 have e1(x:Param):x.val∈Icc (0:ℝ) 1:=⟨x.property.1.le,x.property.2.le.trans (dle.trans (min_le_right _ _))⟩
 have material(ε:ℝ)(live:ε∈Ioo (0:ℝ) δ):
    ContMDiffOn STModel STModel ∞ (X ε) O ∧ MapsTo (X ε) O H.outside ∧
      ∀z∈O,mfderiv STModel STModel (X ε) z (t ε z)=H.T (X ε z):=by
  obtain ⟨xs,inM,nt⟩:=vdata ε ⟨live.1,live.2.trans_le dv⟩
  exact ⟨xs.mono uO,inM.mono_left uO,fun z hz=>nt z (uO hz)⟩
 refine ⟨δ,dp,O,oo,sk,material,?_,?_,?_⟩
 · intro a b
   have fs(ε:ℝ)(ep:ε∈Ioo (0:ℝ) δ):ContDiffOn ℝ ∞ (fun z=>G ε z a b) O:=
     rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (X ε) H.g H.g_smooth O oo (material ε ep).1 a b
   have read₀:EqOn (fun z=>G₀ z a b) ((fun q=>h q a b) ∘ π) O:=fun z hz=>congrFun (congrFun (he z (tiny hz)) a) b
   have hg:ContDiffOn ℝ ∞ (fun q=>h q a b) U:=(hc a b).mono tiny
   refine ⟨fs,(hg.comp π.contDiff.contDiffOn (fun _ h=>h)).congr read₀,?_⟩
   apply the_original_uniform_annulus_errors_to_a_genuine_smooth_spatial_trace_control_each_jet_of_both_families_for_all_true_times π U K uo kc ku _ hg _ read₀ _ e1 _ (fun _=>O) (fun _=>oo) (fun _=>sk) (fun p=>fs _ p.property)
   intro I
   obtain ⟨C,cp,rate⟩:=ge a b I
   exact ⟨C,cp,fun p z hz=>rate p.val ⟨p.property.1,p.property.2.trans_le dg⟩ z hz⟩
 · intro a
   have vel(ε:ℝ):ContDiffOn ℝ ∞ (fun z=>t ε z a) O:=by
     have vsm:ContDiffOn ℝ ∞ (V₀ ε) O:=vs.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z h=>⟨mem_univ _,(uO h).2⟩)
     exact (axisRead a).contDiff.contDiffOn.comp vsm (mapsTo_univ _ _)
   let inj:=chargedGaussianAngleInjection
   have pack(y:Y):β (inj y)=y:=by ext <;>simp [β,inj,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
   let h₀:=fun q:ℝ×Y=>V₀ 0 (inj q.2) a
   have sc:ContDiffOn ℝ ∞ h₀ U:=by
    intro q hq
    have oe:IsOpen ((univ:Set ℝ)×ˢ(β ⁻¹' e.target)):=isOpen_univ.prod (e.open_target.preimage β.continuous)
    have im:(0,inj q.2)∈(univ:Set ℝ)×ˢ(β ⁻¹' e.target):=⟨mem_univ _,by change β (inj q.2)∈e.target;rw [pack];exact ek hq.2⟩
    have hd:ContDiffAt ℝ ∞ (fun q:ℝ×Y=>((0:ℝ),inj q.2)) q:=contDiffAt_const.prodMk (inj.contDiff.contDiffAt.comp _ contDiffAt_snd)
    exact ((axisRead a).contDiff.contDiffAt.comp q ((vs.contDiffAt (oe.mem_nhds im)).comp q hd)).contDiffWithinAt
   have hread:EqOn (fun z:E=>t 0 z a) (h₀∘π) O:=by
     intro z hz;change V₀ 0 z a=V₀ 0 (inj (β z)) a;dsimp only [V₀];rw [pack]
   refine ⟨fun ε _=>vel ε,vel 0,?_⟩
   apply the_original_uniform_annulus_errors_to_a_genuine_smooth_spatial_trace_control_each_jet_of_both_families_for_all_true_times π U K uo kc ku h₀ sc _ hread _ e1 _ (fun _=>O) (fun _=>oo) (fun _=>sk) (fun p=>vel p.val)
   intro I
   let v:ℝ:=orientedStationaryTime up 1*(eAxis 0 a)
   have df(ε:ℝ):(fun z=>t ε z a-t 0 z a)=(fun _:E=>ε*v):=by
     funext z;dsimp [t,originalSharpCorotatingWrittenVelocity,v];simp [mul_assoc]
   cases I with
   | nil=>exact ⟨|v|,abs_nonneg _,fun p z hz=>by rw [df];change |p.val*v| ≤ |v| * p.val;rw [abs_mul,abs_of_pos p.property.1,mul_comm]⟩
   | cons k I=>
      refine ⟨0,le_rfl,?_⟩
      intro p z hz
      rw [df,←original_sharp_scalar_annular_vector_word_is_its_true_four_column_word,every_positive_order_true_spacetime_directional_word_of_a_constant_end_parameter_vanishes]
      simp
 · intro k
   let slot:=originalSharpADMPotentialSlot k
   have typ:(⇑slot:V₃→ℝ)=Prod.fst ∨ (⇑slot:V₃→ℝ)=(fun w=>w.2.1) ∨ (⇑slot:V₃→ℝ)=(fun w=>w.2.2):=by fin_cases k <;>first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
   have fs(ε:ℝ)(ep:ε∈Ioo (0:ℝ) δ):ContDiffOn ℝ ∞ (pot k ε) O:=by
     obtain ⟨a,b,c⟩:=every_genuine_smooth_positive_material_anchor_keeps_all_three_actual_ADM_ernst_potentials_smooth H adm (X ε) O (material ε ep).2.1 (material ε ep).1
     exact slot.contDiff.contDiffOn.comp (a.prodMk (b.prodMk c)) (mapsTo_univ _ _)
   let h₀:=fun q:ℝ×Y=>slot (horizon (e.symm q.2))
   have sc:ContDiffOn ℝ ∞ h₀ U:=by
     intro q hq
     have cs:ContMDiffAt PC PC ∞ e.symm q.2:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds (ek hq.2))
     have snd:ContMDiffAt 𝓘(ℝ,ℝ×Y) PC ∞ Prod.snd q:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
     exact (slot.contDiff.contDiffAt.comp q (contMDiffAt_iff_contDiffAt.mp ((hor _).comp q (cs.comp q snd)))).contDiffWithinAt
   have hread:EqOn (ref k) (h₀∘π) O:=fun _ _=>rfl
   refine ⟨fs,(sc.comp π.contDiff.contDiffOn (fun _ h=>h)).congr hread,?_⟩
   apply the_original_uniform_annulus_errors_to_a_genuine_smooth_spatial_trace_control_each_jet_of_both_families_for_all_true_times π U K uo kc ku h₀ sc _ hread _ e1 _ (fun _=>O) (fun _=>oo) (fun _=>sk) (fun p=>fs _ p.property)
   intro I;obtain ⟨C,cp,price⟩:=pe slot typ I
   exact ⟨C,cp,fun p z hz=>price p.val ⟨p.property.1,p.property.2.trans_le de⟩ z hz⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_extreme_physical_writer_and_its_three_original_ADM_primitive_fields_pay_uniform_joint_word_bounds_and_linear_errors_on_every_compact_spatial_annulus_at_all_times
