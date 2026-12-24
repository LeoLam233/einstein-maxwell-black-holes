import C30RSeatEndsTheSameGenuineExtremeSpacetimeEndPaysJointAllWordBoundsAndUniformLinearErrorsForItsOriginalMetricVelocityAndThreeArbitrarilyIndexedPhysicalADMReadingsOnEveryTrueAngularAnnulusR2
import C30RSeatEndsTheGenuineCorotatingExtremeLimitReadsTheOriginalNegativeStationaryNormAndRankOneSharpMetricOnExactlyItsNativeAngularScreenWithoutChangingTheDriftR3
import C30RSeatSpin.OriginalPhysicalTheTrueExtremeAmbientMetricGeneratorAndThreeGaugedPotentialsSupplyTheOneUniformFinalGramInputR3

/-! Route the literal counted degenerate end, not a second background
annulus, to the primitive Gram limit and every original four-axis
field estimate used on its final physical graph. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge ChartCovariance RestHarmonic
open Recovery StationaryRicci StationaryTransform StationaryPrimitive StationaryRotation KNConverse
open C30RSeatEnds EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "V₃" => (ℝ×(ℝ×ℝ))

private theorem finite_real_zeroth_original_physical_bound_and_error
    {ι : Type*} [Fintype ι] (K O : Set E) (δ : ℝ) (dp : 0<δ)
    (f : ι→ℝ→E→ℝ) (p : ι→E→ℝ)
    (book : ∀i,OriginalPhysicalSharpJetOnRoom K O δ (f i) (p i)) :
    ∃C≥0,(∀i z,z∈K→|p i z|≤C) ∧ ∀a∈Ioo (0:ℝ) δ,∀i z,z∈K→|f i a z-p i z|≤C*a := by
  choose A An B Bn h using (fun i=>(book i).2.2 [])
  let C := ∑ i : ι,(A i+B i)
  have Cn : 0≤C := Finset.sum_nonneg (fun i _=>add_nonneg (An i) (Bn i))
  have sm (i : ι) : A i+B i≤C :=
    Finset.single_le_sum (f:=fun i=>A i+B i) (fun j _=>add_nonneg (An j) (Bn j)) (Finset.mem_univ i)
  have Ca (i : ι) : A i≤C := (le_add_of_nonneg_right (Bn i)).trans (sm i)
  have Cb (i : ι) : B i≤C := (le_add_of_nonneg_left (An i)).trans (sm i)
  have mem : δ/2∈Ioo (0:ℝ) δ := ⟨by positivity,by linarith⟩
  refine ⟨C,Cn,fun i z hz=>?_,fun a ha i z hz=>?_⟩
  · have r : |p i z|≤A i := by
      simpa only [originalSharpAnnularVectorJet,Real.norm_eq_abs] using (h i ⟨δ/2,mem⟩ z hz).2.1
    exact r.trans (Ca i)
  · have row : |f i a z-p i z|≤B i*a := by
      simpa only [originalSharpAnnularVectorJet,Real.norm_eq_abs] using (h i ⟨a,ha⟩ z hz).2.2
    exact row.trans (mul_le_mul_of_nonneg_right (Cb i) ha.1.le)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

set_option maxHeartbeats 2200000 in
theorem the_actual_extreme_end_on_its_prescribed_physical_radius_angle_annulus_supplies_the_complete_original_ambient_input_for_the_final_measured_cylinder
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
 let foot := π ⁻¹' K
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G₀:=actualCorotatingLimitingMetric A Γ W Φ i
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up i
 let aH := fun z=>horizon ((chartAt Y i).symm (chargedGaussianAngleProjection z))
 let α:=adm.a⁻¹
 let U₀ := fun z=>
   let x := aH z
   let f := -(α^2*chartB G₀ z (t 0 z) (t 0 z))
   Complex.mk ((1-f+(α*x.1)^2+(α*x.2.1)^2)/2) (-(α^2*x.2.2)/2)
 let T := fun x z=>α • t x z
 let ε := fun s : ℝ=>Real.exp (-s)
 let P := fun s z=>(restMassActualNativeSpacetimeTensorPull (X (ε s)) H.g z,T (ε s) z,
   (1-knActualRawPhysicalMarkedErnst H adm (X (ε s) z))/2)
 let P₀ := fun z=>(G₀ z,T 0 z,U₀ z)
 let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr adm.a0)
 let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr adm.a0) H.R
 let o:=knActualOrientationOnIdenticalOriginalRegion reg adm.orientation
 let DF:=actualOrientedDual adm.orientation H.g H.F
 let KR:=knActualPhysicalCorrectedRealTwo H' o (fun m=>α*adm.electric m) (fun m=>α*adm.magnetic m)
 let KI:=actualCorrectedTwistTwo H' o (fun m=>α*adm.electric m) (fun m=>α*adm.magnetic m)
 ∃O:Set E,IsOpen O ∧ foot⊆O ∧ ContinuousOn P₀ O ∧ TendstoUniformlyOn P P₀ atTop foot ∧
 (∀z∈foot,(1:ℝ)/2≤(U₀ z).re) ∧
 ∃B≥0,∀ᶠ s : ℝ in atTop,∀z∈foot,
   let m := X (ε s) z
   let U := (1-knActualRawPhysicalMarkedErnst H adm m)/2
   (mfderiv STModel STModel (X (ε s)) z) (T (ε s) z)=α • H.T m ∧
   MDifferentiableAt STModel STModel (X (ε s)) z ∧ m∈H.outside ∧
   ‖T (ε s) z‖≤B ∧ ‖U‖≤B ∧ ‖knActualOriginalCoulombPotentialAt H adm m‖≤B ∧
   (1:ℝ)/4≤U.re ∧ (1:ℝ)/2≤1+H.g m (α • H.T m) (α • H.T m) ∧
   ∀a b : Ix4,
   |restMassActualNativeSpacetimeTensorPull (X (ε s)) H.g z a b|≤B ∧
   |restMassActualNativeSpacetimeTensorPull (X (ε s)) H.F z a b|≤B ∧
   |restMassActualNativeSpacetimeTensorPull (X (ε s)) DF z a b|≤B ∧
   |restMassActualNativeSpacetimeTensorPull (X (ε s)) KR z a b|≤B ∧
   |restMassActualNativeSpacetimeTensorPull (X (ε s)) KI z a b|≤B := by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static
 obtain ⟨hor,horS,horT,horW,proof⟩ :=
   the_same_genuine_extreme_physical_writer_and_its_three_original_ADM_primitive_fields_pay_uniform_joint_word_bounds_and_linear_errors_on_every_compact_spatial_annulus_at_all_times
     adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static
 refine ⟨hor,horS,horT,horW,?_⟩
 intro i K kc kfoot π foot X G₀ t aH α U₀ t' ε P P₀ H' reg o DF KR KI
 obtain ⟨δ,δp,O,Oo,footO,positive,gprice,tprice,pprice⟩ := proof i K kc kfoot
 obtain ⟨δF,δFp,BF,BFn,axis⟩ :=
   the_same_actual_extreme_corotating_end_uniformly_bounds_all_four_axis_components_of_the_original_unrotated_metric_Faraday_Hodge_and_the_two_corrected_Komar_fields_in_the_true_ADM_normalization_at_all_real_times
     adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static i K kc kfoot
 let g := fun (k:Ix4×Ix4) a z=>restMassActualNativeSpacetimeTensorPull (X a) H.g z k.1 k.2
 let g₀ := fun (k:Ix4×Ix4) z=>G₀ z k.1 k.2
 let pot := fun (k:Fin 3) a z=>originalSharpADMPotentialSlot k (adm.electric (X a z),adm.magnetic (X a z),adm.twist (X a z))
 let pot₀ := fun (k:Fin 3) z=>originalSharpADMPotentialSlot k (aH z)
 obtain ⟨Bg,Bgn,Bg₀,ge⟩ := finite_real_zeroth_original_physical_bound_and_error foot O δ δp g g₀ (fun k=>gprice k.1 k.2)
 obtain ⟨Bt,Btn,Bt₀,_⟩ := finite_real_zeroth_original_physical_bound_and_error foot O δ δp
   (fun (k:Ix4) a z=>t a z k) (fun k z=>t 0 z k) tprice
 obtain ⟨Bp,Bpn,Bp₀,pe⟩ := finite_real_zeroth_original_physical_bound_and_error foot O δ δp pot pot₀ pprice
 let Bt' := ∑k : Ix4,Bt*‖eAxis k‖
 have Bt'n : 0≤Bt' := Finset.sum_nonneg (fun _ _=>mul_nonneg Btn (norm_nonneg _))
 have v0 (z:E) (hz:z∈foot) : ‖t 0 z‖≤Bt' := by
   rw [←sum_smul_eAxis (t 0 z)]
   apply (norm_sum_le _ _).trans
   apply Finset.sum_le_sum
   intro k _
   rw [norm_smul,Real.norm_eq_abs]
   exact mul_le_mul_of_nonneg_right (Bt₀ k z hz) (norm_nonneg _)
 let B₀ := max Bg (max Bp Bt')
 let C₀ := max Bg Bp
 have b0 : 0≤B₀ := Bgn.trans (le_max_left _ _)
 have c0 : 0≤C₀ := Bgn.trans (le_max_left _ _)
 let κ := orientedStationaryTime up 1
 have small (a:ℝ) (z:E) : t a z-t 0 z=(a*κ) • eAxis 0 := by
   unfold t originalSharpCorotatingWrittenVelocity κ
   simp only [zero_mul,zero_smul,zero_add]
   abel
 let eH := fun z=>(aH z).1
 let bH := fun z=>(aH z).2.1
 let cH := fun z=>(aH z).2.2
 have e0(z:E)(hz:z∈foot):|eH z|≤Bp := Bp₀ 0 z hz
 have b00(z:E)(hz:z∈foot):|bH z|≤Bp := Bp₀ 1 z hz
 have c00(z:E)(hz:z∈foot):|cH z|≤Bp := Bp₀ 2 z hz
 have nonneg (z:E) (hz:z∈foot) : 0≤chartB G₀ z (t 0 z) (t 0 z) := by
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
   let χ := chartAt Y i
   let g := fun w:ℝ×Y=>χ (D.P.eval (orientedStationaryTime up w.1) (χ.symm w.2))
   let ξ := fderiv ℝ g (0,chargedGaussianAngleProjection z) (1,0)
   have ht : t 0 z=ξ.1 • eAxis 2+ξ.2 • eAxis 3 := by
     unfold t originalSharpCorotatingWrittenVelocity ξ g χ
     simp only [zero_mul,zero_smul,zero_add]
   rw [ht]
   exact neg_nonpos.mp
     (the_same_true_degenerate_corotating_limiting_metric_has_the_actual_original_stationary_covector_and_its_rank_one_deformation_changes_only_the_same_angular_metric_and_the_common_scale
       A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z
       (kfoot hz).1 (kfoot hz).2 ξ 1 0).2.1
 have timeC : Tendsto ε atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
 have ep : ∀ᶠ s in atTop,0<ε s := Filter.Eventually.of_forall (fun _=>Real.exp_pos _)
 have phy := the_same_all_real_time_original_metric_generator_and_ADM_potential_rows_give_the_joint_uniform_Ernst_ambient_limit_and_late_projective_margins
   atTop ε timeC ep adm foot X G₀ t (t 0) eH bH cH κ B₀ C₀ δ b0 c0 δp
   (fun z hz=>⟨(v0 z hz).trans ((le_max_right _ _).trans (le_max_right _ _)),
     (fun a b=>(Bg₀ (a,b) z hz).trans (le_max_left _ _)),nonneg z hz,
     (e0 z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (b00 z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (c00 z hz).trans ((le_max_left _ _).trans (le_max_right _ _))⟩) (by
       intro ε he z hz
       have d := (positive ε he).2.2 z (footO hz)
       have a : Bg*ε≤C₀*ε := mul_le_mul_of_nonneg_right (le_max_left _ _) he.1.le
       have b : Bp*ε≤C₀*ε := mul_le_mul_of_nonneg_right (le_max_right _ _) he.1.le
       refine ⟨d,small ε z,fun i j=>(ge ε he (i,j) z hz).trans a,?_,?_,?_⟩
       · exact (pe ε he 0 z hz).trans b
       · exact (pe ε he 1 z hz).trans b
       · exact (pe ε he 2 z hz).trans b)
 obtain ⟨limit,ur0,B,Bn,late⟩ := phy
 refine ⟨O,Oo,footO,?_,limit,ur0,?_⟩
 · have Gc (i j : Ix4) : ContinuousOn (fun z=>G₀ z i j) O := (gprice i j).2.1.continuousOn
   have mc : ContinuousOn G₀ O := continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (Gc i))
   have cT (i : Ix4) : ContinuousOn (fun z=>t 0 z i) O := (tprice i).2.1.continuousOn
   have yc : ContinuousOn (t 0) O := by
     have mat (z : E) : t 0 z=∑i : Ix4,(t 0 z i) • eAxis i := (sum_smul_eAxis _).symm
     exact (continuousOn_finsetSum _ (fun i _=>(cT i).smul continuousOn_const)).congr (fun z _=>mat z)
   have eC : ContinuousOn eH O := (pprice 0).2.1.continuousOn
   have bC : ContinuousOn bH O := (pprice 1).2.1.continuousOn
   have cC : ContinuousOn cH O := (pprice 2).2.1.continuousOn
   let f := fun z=> -(α^2*chartB G₀ z (t 0 z) (t 0 z))
   have fc : ContinuousOn f O := by
     unfold f
     simp only [chartB_eval]
     apply (continuousOn_const.mul ?_).neg
     exact continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun j _=>
       (Gc i j).mul ((cT i).mul (cT j))))
   have eRe : ContinuousOn (fun z=>(1-f z+(α*eH z)^2+(α*bH z)^2)/2) O :=
     (((continuousOn_const.sub fc).add (((continuousOn_const.mul eC)).pow 2)).add
       ((continuousOn_const.mul bC).pow 2)).div_const 2
   have eIm : ContinuousOn (fun z=>-(α^2*cH z)/2) O :=
     ((continuousOn_const.mul cC).neg).div_const 2
   have uPair (a b : ℝ) : Complex.mk a b=(a:ℂ)+(b:ℂ)*Complex.I := by apply Complex.ext <;> simp
   have uC : ContinuousOn U₀ O :=
     ((Complex.continuous_ofReal.comp_continuousOn eRe).add
       ((Complex.continuous_ofReal.comp_continuousOn eIm).mul continuousOn_const)).congr
       (fun z _=>uPair _ _)
   have tC : ContinuousOn (t' 0) O := (continuousOn_const (c:=α)).smul yc
   exact mc.prodMk (tC.prodMk uC)
 · refine ⟨max B BF,Bn.trans (le_max_left _ _),?_⟩
   filter_upwards [late,ep,timeC.eventually (Iio_mem_nhds (lt_min δp δFp))] with s hs es cs
   intro z hz
   have de : ε s∈Ioo (0:ℝ) δ := ⟨es,cs.trans_le (min_le_left _ _)⟩
   have fe : ε s∈Ioo (0:ℝ) δF := ⟨es,cs.trans_le (min_le_right _ _)⟩
   obtain ⟨ts,us,ph,ur,q,tw⟩ := hs z hz
   obtain ⟨ds,live,dt⟩ := positive (ε s) de
   refine ⟨tw,((ds.contMDiffAt (Oo.mem_nhds (footO hz))).mdifferentiableAt (by simp)),live (footO hz),
     ts.trans (le_max_left _ _),us.trans (le_max_left _ _),ph.trans (le_max_left _ _),ur,q,?_⟩
   intro a b
   obtain ⟨e,f,j,k,l⟩:=axis (ε s) fe z hz a b
   exact ⟨e.trans (le_max_right _ _),f.trans (le_max_right _ _),j.trans (le_max_right _ _),
     k.trans (le_max_right _ _),l.trans (le_max_right _ _)⟩

#print axioms the_actual_extreme_end_on_its_prescribed_physical_radius_angle_annulus_supplies_the_complete_original_ambient_input_for_the_final_measured_cylinder

end
end EMClassification.Tod3.C30RSeatFlux
