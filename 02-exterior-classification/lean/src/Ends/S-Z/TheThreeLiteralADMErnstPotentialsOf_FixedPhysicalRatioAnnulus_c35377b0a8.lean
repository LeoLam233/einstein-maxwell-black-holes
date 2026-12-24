import C30RSeatEndsTheSameOriginalExtremeEndHasEveryScaledSpacetimeJetOfItsThreeLiteralRatioNormalizedADMPotentialsAtItsOwnCompactAnnulusWithItsRealCorotatingClockAndMaterialAngleR4
import C30RSeatEndsTheActualRescaledAnnulusSharesItsCompactSlabJetRatesWithEveryTrueTimeOnTheSameSpatialAnnulusBecauseThePhysicalPeriodShrinksToZeroR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


private theorem scalarOriginalFiniteClockReconstruction (z:E):
 originalChargedNativePhaseVector (axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z)=z:=by
 ext i;fin_cases i <;>simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
private theorem scalarOriginalCompactFundamentalClockSlice (T:ℝ)(K:Set (ℝ×Y))(kc:IsCompact K):
 IsCompact {z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
 let F:=originalChargedNativePhaseVector
 have fc:Continuous F:=by unfold F originalChargedNativePhaseVector;fun_prop
 have eq:F '' (Icc (0:ℝ) T×ˢK)={z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
  ext z;constructor
  · rintro ⟨p,⟨ht,hk⟩,rfl⟩
    have r:axisRead 1 (F p)=p.2.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have t:axisRead 0 (F p)=p.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have y:chargedGaussianAngleProjection (F p)=p.2.2:=by ext <;>simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
    exact ⟨by change (axisRead 1 (F p),chargedGaussianAngleProjection (F p))∈K;rw [r,y];exact hk, t.symm ▸ ht⟩
  · rintro ⟨hz,ht⟩
    exact ⟨(axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z),⟨ht,hz⟩,scalarOriginalFiniteClockReconstruction z⟩
 rw [←eq];exact (isCompact_Icc.prod kc).image fc

theorem the_three_original_ADM_gauged_electric_magnetic_and_twist_potentials_have_uniform_linear_jet_errors_on_all_true_times_of_the_same_normalized_corotating_annulus
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(R:OriginalC30RSignedDegreeSection H)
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
 (curve:∀x,IsMIntegralCurve (fun s:ℝ=>Φ (x,s)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) (Γinv:∀s y,Γ (Φ (y,s))=Γ y)(per:∃a>0,∀x,Φ (x,a)=x),
 ∃p>0,∃δ>0,∃g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g ∧
  (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (j r (v,y)),adm.magnetic (j r (v,y)),adm.twist (j r (v,y)))) ∧
  (∀r v y,g (r,v+p,y)=g (r,v,y)) ∧ (∀v y,g (0,v,y)=g (0,0,y)) ∧
  (∀s y,g (0,0,D.P.eval s y)=g (0,0,y)) ∧ (∀s y,g (0,0,Φ (y,s))=g (0,0,y)) ∧
  ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢ(chartAt Y i).target→
   ∃η>0,∀(π:V₃→ℝ), (π=Prod.fst ∨ π=(fun q=>q.2.1) ∨ π=(fun q=>q.2.2))→
   ∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) η,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
    |gncActualOrdinaryWord I (fun w=>let m:=originalChargedScaledCorotatingEvent j i Γ Φ ε w
      π (adm.electric m,adm.magnetic m,adm.twist m)-π (g (0,0,(chartAt Y i).symm (chargedGaussianAngleProjection w)))) z|≤L*ε:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde inv W Φ read sm init curve grp Γinv φper
 obtain ⟨p,pp,δ,dp,g,smooth,actual,periodic,axis,stable,material,localCost⟩:=
    the_actual_electric_magnetic_and_Ernst_potentials_of_the_same_normalized_extreme_end_converge_with_every_jet_on_the_true_corotating_scaled_annulus_to_their_own_invariant_angular_traces adm R c D up T ch u V N model period cycles A owns Γ gs gp pde inv W Φ read sm init curve grp Γinv φper
 refine ⟨p,pp,δ,dp,g,smooth,actual,periodic,axis,stable,material,?_⟩
 intro i K kc good
 let S₀:={z:E|(axisRead 1 z,chargedGaussianAngleProjection z)∈K}
 obtain ⟨k,co⟩:=c.property
 have ck:connectedComponent k=c.val:=co
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 k
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (ck ▸ geom.2.1)
 obtain ⟨mΓ,hmΓ⟩:=(isCompact_range gs.continuous).bddAbove
 let G:=max 1 mΓ
 have Gp:0<G:=zero_lt_one.trans_le (le_max_left _ _)
 obtain ⟨m,hm⟩:=(kc.image (continuous_fst : Continuous (fun a:ℝ×Y=>a.1))).bddAbove
 let B:=max m 1+1
 have bp:0<B:=by dsimp only [B];have k:=le_max_right m 1;linarith
 let O:=(axisRead 1) ⁻¹' Ioo (0:ℝ) B ∩ chargedGaussianAngleProjection ⁻¹' (chartAt Y i).target
 have oo:IsOpen O:=(isOpen_Ioo.preimage (axisRead 1).continuous).inter ((chartAt Y i).open_target.preimage chargedGaussianAngleProjection.continuous)
 have inc:S₀⊆O:=by
   intro w hw
   have mem:(axisRead 1 w,chargedGaussianAngleProjection w)∈K:=hw
   exact ⟨⟨(good mem).1,((hm (mem_image_of_mem Prod.fst mem)).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩,(good mem).2⟩
 have rr(q:E)(s:ℝ):axisRead 1 (q+s • eAxis 0)=axisRead 1 q:=by simp [axisRead,eAxis]
 have aa(q:E)(s:ℝ):chargedGaussianAngleProjection (q+s • eAxis 0)=chargedGaussianAngleProjection q:=by ext <;>simp [chargedGaussianAngleProjection,axisRead,eAxis]
 have os:∀z∈O,∀s:ℝ,z+s • eAxis 0∈O:=by intro z hz s;change axisRead 1 _∈Ioo (0:ℝ) B ∧ chargedGaussianAngleProjection _∈(chartAt Y i).target;rw [rr,aa];exact hz
 have ss:∀z∈S₀,∀s:ℝ,z+s • eAxis 0∈S₀:=by intro z hz s;change (axisRead 1 _,chargedGaussianAngleProjection _)∈K;rw [rr,aa];exact hz

 let K₀:={z∈S₀|axisRead 0 z∈Icc (0:ℝ) p}
 have kc₀:IsCompact K₀:=scalarOriginalCompactFundamentalClockSlice p K kc
 obtain ⟨t,tp,slab⟩:=localCost i K₀ kc₀ (fun z hz=>⟨(good hz.1).1,(good hz.1).2⟩)
 have bp':0<B+1:=by linarith
 let δ':=δ/(G*(B+1))
 have δ'p:0<δ':=div_pos dp (mul_pos Gp bp')
 refine ⟨min t (min δ' 1),lt_min tp (lt_min δ'p zero_lt_one),?_⟩
 intro π which I
 obtain ⟨C,cp,rate⟩:=slab π which I
 refine ⟨C,cp,?_⟩
 intro ε ep z zs
 have et:ε<t:=ep.2.trans_le (min_le_left _ _)
 have eδ:ε<δ':=ep.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
 have e1:ε<1:=ep.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
 let fields:=fun m:M=>(adm.electric m,adm.magnetic m,adm.twist m)
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let f:=fun w:E=>π (fields (X w))-π (g (0,0,(chartAt Y i).symm (chargedGaussianAngleProjection w)))
 have per(q:E)(hq:q∈O):f (q+(ε*p) • eAxis 0)=f q:=by
   let r:=axisRead 1 q;let v:=axisRead 0 q
   let y:=Φ ((chartAt Y i).symm (chargedGaussianAngleProjection q),-Real.log (ε*r))
   have r0:0<r:=hq.1.1
   have raw:Γ y*(ε*r)∈Ioo (0:ℝ) δ:=by
     have gr:Γ y*r<G*(B+1):=(mul_le_mul_of_nonneg_right ((hmΓ (mem_range_self y)).trans (le_max_right _ _)) r0.le).trans_lt (mul_lt_mul_of_pos_left (hq.1.2.trans (lt_add_one B)) Gp)
     have bd:ε*(Γ y*r)<δ:=(mul_lt_mul_of_pos_left gr ep.1).trans ((lt_div_iff₀ (mul_pos Gp bp')).mp eδ)
     exact ⟨mul_pos (gp _) (mul_pos ep.1 r0),by linarith only [bd,show Γ y*(ε*r)=ε*(Γ y*r) by ring]⟩
   have time:(v+ε*p)/ε-1/(ε*r)=(v/ε-1/(ε*r))+p:=by field_simp [ep.1.ne',r0.ne'];ring
   have ve:axisRead 0 (q+(ε*p) • eAxis 0)=v+ε*p:=by simp [v,axisRead,eAxis]
   have xx:X (q+(ε*p) • eAxis 0)=j (Γ y*(ε*r)) ((v/ε-1/(ε*r))+p,y):=by
      dsimp only [X,originalChargedScaledCorotatingEvent,originalLinearPhaseReading]
      rw [rr,aa,ve];change j _ ((v+ε*p)/ε-1/(ε*r),y)=_;rw [time]
   have x₀:X q=j (Γ y*(ε*r)) (v/ε-1/(ε*r),y):=rfl
   dsimp only [f];rw [xx,x₀,aa]
   exact congrArg (fun a:V₃=>π a-π (g (0,0,(chartAt Y i).symm (chargedGaussianAngleProjection q))))
     (((actual _ raw (_+p) y).symm.trans (periodic _ _ y)).trans (actual _ raw _ y))
 have pd:=all_native_ordinary_words_of_a_scalar_preserve_a_genuine_time_translation_if_its_values_do_on_the_original_open_room O oo f ((ε*p) • eAxis 0) per I
 obtain ⟨q,qs,qt,_,eqv⟩:=gnc_actual_same_period_fundamental_representative S₀ (gncActualOrdinaryWord I f) (ε*p) (mul_pos ep.1 pp) ss (fun v hv=>pd v (inc hv)) z zs
 have cap:axisRead 0 q≤p:=qt.2.trans ((mul_le_mul_of_nonneg_right e1.le pp.le).trans_eq (one_mul _))
 change |gncActualOrdinaryWord I f z|≤_
 rw [←eqv];exact rate ε ⟨ep.1,et⟩ q ⟨qs,qt.1,cap⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_three_original_ADM_gauged_electric_magnetic_and_twist_potentials_have_uniform_linear_jet_errors_on_all_true_times_of_the_same_normalized_corotating_annulus
