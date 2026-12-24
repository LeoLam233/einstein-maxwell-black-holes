import C30RTod5TheSameActualChargedExtremeMetricOnEveryPositiveRatioPaysItsFullJointScaleAndParameterTwoJetAndTemporalReservesR3
import C30RTod5OneTrueStationaryQuotientJetControlsTheWholePhysicalTimeCylinderAndItsJointParameterWordPerturbationsR2
import C30RTod5OneTrueCompactPhysicalMatrixFamilyPaysItsUniformDeterminantAndDualTimeMarginsToEveryNearbyActualSharpWriter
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


open WedgeEdge
/-- The order of the original word is the order of the real four basis slots: the
head is the outer differential, not a new convention for the horizon chart. -/
private theorem trueExtremeWordValue6 (f:E→ℝ) (n:ℕ) (x:E)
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
private theorem trueFullFourJetBound6 (n:ℕ)(A:ContinuousMultilinearMap ℝ (fun _:Fin n=>E) ℝ)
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
    exact Finset.prod_le_prod₀ (fun i _=>norm_nonneg _) (fun i _=>Tod4.c30rTod5_each_literal_four_axis_value_is_paid_by_the_same_euclidean_physical_tangent (v i) (r i))
  rw [expand]
  calc
    _≤∑r:Fin n→Ix4,‖(∏i:Fin n,(v i) (r i)) • A (fun i=>eAxis (r i))‖:=norm_sum_le _ _
    _≤∑r:Fin n→Ix4,(C r*ε)*V:=Finset.sum_le_sum (fun r _=>by
      rw [norm_smul,mul_comm _ V]
      exact mul_le_mul (est r) (paid r) (norm_nonneg _) (Finset.prod_nonneg (fun i _=>norm_nonneg _)))
    _=_:=by rw [←Finset.sum_mul,←Finset.sum_mul]

theorem c30rTod6_the_whole_original_corotating_extreme_metric_remainder_is_linearly_small_in_every_true_frechet_jet_on_each_material_annulus_uniform_in_time_and_closed_parameter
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

 ∀ (i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G:=fun ε s=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
 let G₀:=fun s q=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s q
 ∃η>0,∀a b:Ix4,∀n:ℕ,∃C≥0,
  ∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
  ‖iteratedFDeriv ℝ n (fun q=>G ε s q a b-G₀ s q a b) z‖≤C*ε:=by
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
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 let Jactual:=fun (s:ℝ)(y:↥c.val)=>j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))
 have transfer(y:↥c.val):Tendsto (fun s:ℝ=>let m:=Jactual s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)):=by
   apply (trace y).congr'
   filter_upwards [clocked] with s hs
   rw [hs y]
 obtain ⟨hs,_,potI,words⟩:=the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static Jactual horizon (fun _ _=>rfl) transfer
 intro i K Kc KU π X G G₀
 obtain ⟨η,ηp,word⟩:=words i K Kc KU
 refine ⟨η,ηp,?_⟩
 intro a b n
 let G₁:=fun ε s q=>G ε s q a b
 let G₂:=fun s q=>G₀ s q a b
 have pricing(r:Fin n→Ix4):∃L≥0,∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
     |gncActualOrdinaryWord (List.ofFn r) (G₁ ε s) z-gncActualOrdinaryWord (List.ofFn r) (G₂ s) z|≤L*ε ∧
      ContDiffAt ℝ ∞ (G₁ ε s) z ∧ ContDiffAt ℝ ∞ (G₂ s) z:=
    word a b (List.ofFn r)
 choose L Lp H using pricing
 refine ⟨∑r,L r,Finset.sum_nonneg (fun r _=>Lp r),?_⟩
 intro ε hε s hs z hz
 change ‖iteratedFDeriv ℝ n (G₁ ε s - G₂ s) z‖≤_
 have zS:= (H (fun _=>0) ε hε s hs z hz).2
 have fs:ContDiffAt ℝ (n:ℕ∞ω) (G₁ ε s) z:=zS.1.of_le (by simp)
 have gs:ContDiffAt ℝ (n:ℕ∞ω) (G₂ s) z:=zS.2.of_le (by simp)
 apply trueFullFourJetBound6 n _ L Lp ε hε.1.le
 intro r
 rw [iteratedFDeriv_sub_apply fs gs,ContinuousMultilinearMap.sub_apply,Real.norm_eq_abs,
    trueExtremeWordValue6 _ n z fs r,trueExtremeWordValue6 _ n z gs r]
 exact (H r ε hε s hs z hz).1

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_whole_original_corotating_extreme_metric_remainder_is_linearly_small_in_every_true_frechet_jet_on_each_material_annulus_uniform_in_time_and_closed_parameter
