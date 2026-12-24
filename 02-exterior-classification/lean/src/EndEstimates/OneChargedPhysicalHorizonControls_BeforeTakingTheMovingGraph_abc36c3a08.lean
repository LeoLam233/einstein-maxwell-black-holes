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
/-- The order of the original word is the order of the real four basis slots: the
head is the outer differential, not a new convention for the horizon chart. -/
private theorem scalarErnstWordNZ (f:E→ℝ) (n:ℕ) (x:E)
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
private theorem scalarFullJetNZ (n:ℕ)(A:ContinuousMultilinearMap ℝ (fun _:Fin n=>E) ℝ)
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
private theorem sameCompactScalarPricesNZ {Zout:Type*}[NormedAddCommGroup Zout][NormedSpace ℝ Zout]
    (g:E→Zout)(U K:Set E)(o:IsOpen U)(kc:IsCompact K)(sub:K⊆U)(sm:ContDiffOn ℝ ∞ g U)(n:ℕ):
    ∃b≥1,∀i:ℕ,i≤n→∀x∈K,‖iteratedFDeriv ℝ i g x‖≤b:=by
  have ex(i:Fin (n+1)):∃C≥0,∀x∈K,‖iteratedFDeriv ℝ i.val g x‖≤C:=by
    have cc:=((ContinuousOn.continuousOn_iteratedFDeriv sm o (by simp : (i.val:ℕ∞ω)≤∞)).norm).mono sub
    obtain ⟨C,bd⟩:=kc.bddAbove_image cc
    exact ⟨max C 0,le_max_right _ _,fun x hx=>(bd (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose C Cp pay using ex
  refine ⟨1+∑i,C i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>Cp i)),?_⟩
  intro j hj x hx
  let i:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  exact (pay i x hx).trans ((Finset.single_le_sum (fun k _=>Cp k) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

private theorem weightedScalarChangeNZ {ι:Type*}
    (f:ι→E→ℝ)(Ψ:E→E)(w:E→ℝ)(U V K L:Set E)
    (Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)
    (sm:ContDiffOn ℝ ∞ Ψ U)(ws:ContDiffOn ℝ ∞ w U)
    (uv:MapsTo Ψ U V)(kl:MapsTo Ψ K L)(p:ι→ℝ)(pp:∀e,0≤p e)
    (fs:∀e,ContDiffOn ℝ ∞ (f e) V)(n:ℕ)
    (paid:∀i:ℕ,i≤n→∃b≥0,∀e y,y∈L→‖iteratedFDeriv ℝ i (f e) y‖≤b*p e):
    ∃B≥0,∀e x,x∈K→‖iteratedFDeriv ℝ n (fun y=>w y*f e (Ψ y)) x‖≤B*p e:=by
  obtain ⟨D,D1,Dp⟩:=sameCompactScalarPricesNZ Ψ U K Uo Kc KU sm n
  obtain ⟨A,A1,Ap⟩:=sameCompactScalarPricesNZ w U K Uo Kc KU ws n
  choose c cp cpay using (fun i:Fin (n+1)=>paid i.val (Nat.lt_succ_iff.mp i.isLt))
  let C:=∑i,c i
  have C0:0≤C:=Finset.sum_nonneg (fun i _=>cp i)
  let scale(j:ℕ):ℝ:=(j.factorial:ℝ)*C*D^j
  let B:=∑j∈Finset.range (n+1),((n.choose j:ℝ)*A)*scale (n-j)
  have D0:=zero_le_one.trans D1
  have A0:=zero_le_one.trans A1
  have spos(j:ℕ):0≤scale j:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _) C0) (pow_nonneg D0 _)
  refine ⟨B,Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A0) (spos _)),?_⟩
  intro e x hx
  have xU:=KU hx
  have xV:=uv xU
  let F:=f e∘Ψ
  have sF:ContDiffOn ℝ ∞ F U:=(fs e).comp sm uv
  have wW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i w U x‖≤A:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((ws.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    exact Ap i hi x hx
  have ψW(i:ℕ)(il : (1:ℕ) ≤ i)(hi:i≤n):‖iteratedFDerivWithin ℝ i Ψ U x‖≤D^i:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((sm.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    exact (Dp i hi x hx).trans (by simpa only [pow_one] using (pow_le_pow_right₀ D1 il))
  have fW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i (f e) V (Ψ x)‖≤C*p e:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Vo.uniqueDiffOn (((fs e).contDiffAt (Vo.mem_nhds xV)).of_le (by simp)) xV]
    let j:Fin (n+1):=⟨i,Nat.lt_succ_of_le hi⟩
    exact (cpay j e (Ψ x) (kl hx)).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _=>cp k) (Finset.mem_univ j)) (pp e))
  have FW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i F U x‖≤scale i*p e:=by
    have bd:‖iteratedFDerivWithin ℝ i (f e∘Ψ) U x‖≤(i.factorial:ℝ)*(C*p e)*D^i:=
      norm_iteratedFDerivWithin_comp_le (fs e) sm (by simp) Vo.uniqueDiffOn Uo.uniqueDiffOn uv xU
        (fun j hj=>fW j (hj.trans hi)) (fun j jl hj=>ψW j jl (hj.trans hi))
    exact bd.trans_eq (by dsimp only [scale];ring)
  have sw:ContDiffOn ℝ ∞ (fun y=>w y*F y) U:=ws.mul sF
  change ‖iteratedFDeriv ℝ n (fun y=>w y*F y) x‖≤B*p e
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((sw.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
  apply (norm_iteratedFDerivWithin_mul_le ws sF Uo.uniqueDiffOn xU (by simp : (n:ℕ∞ω)≤∞)).trans
  dsimp only [B]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj=>?_ )
  have h:j≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (wW j h) (Nat.cast_nonneg _))
    (FW _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) A0)).trans_eq (by ring)

set_option maxRecDepth 8192 in
theorem c30rTod6_each_original_Ernst_power_on_one_actual_fixed_alpha_extreme_writer_pays_its_true_model_error_and_all_ambient_derivatives_at_each_original_parameter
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
 let ref:=fun (a₁:Fin 3)(u:E)=>originalSharpADMPotentialSlot a₁ (horizon (a.symm (chargedGaussianAngleProjection u)))
 let G₀:=actualCorotatingLimitingMetric A Γ W Φ j₁
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up j₁
 let rawLimit:=fun y=>(fun b:Fin 8→ℝ=>actualSharpEightD b/actualSharpEightQ b) (originalSharpSpacetimeBookEight 0 0 (actualSharpEndBookOfTrace s₀ G₀ (t 0) ref y))
 ∃O:Opens E,z∈O ∧ ∃δ>0,∀ξ:ℝ,
   (∀ε∈Ioo (0:ℝ) δ,ContDiffOn ℝ ∞ (fun y=>(c30rGlobalL Qe s₀ (X₀ ε (Ψ y)))^ξ) O) ∧
   ContDiffOn ℝ ∞ (fun y=>(rawLimit (Ψ y))^ξ) O ∧
   ∀n:ℕ,∃C≥0,∀ε∈Ioo (0:ℝ) δ,∀q∈O,
     ‖iteratedFDeriv ℝ n (fun y=>(c30rGlobalL Qe s₀ (X₀ ε (Ψ y)))^ξ-(rawLimit (Ψ y))^ξ) q‖≤C*ε ∧
     ‖iteratedFDeriv ℝ n (fun y=>(c30rGlobalL Qe s₀ (X₀ ε (Ψ y)))^ξ) q‖≤C:=by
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
 obtain ⟨hs,_,potI,words⟩:=c30rTod6_the_original_Ernst_denominator_and_every_real_power_on_the_same_charged_horizon_have_their_own_full_uniform_spacetime_jet_errors adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static Jactual horizon (fun _ _=>rfl) transfer
 intro s₀ h0 j a p z Ψ X₀ ref G₀ t rawLimit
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
 obtain ⟨δ,δp,all⟩:=words j Kraw Kc Ksub
 let η:=min 1 δ
 have hp:0<η:=lt_min one_pos δp
 let Id:=Ioo (0:ℝ) η
 have small(e:Id):e.val∈Ioo (0:ℝ) δ:=⟨e.property.1,e.property.2.trans_le (min_le_right _ _)⟩
 have one(e:Id):e.val≤1:=e.property.2.le.trans (min_le_left _ _)
 have ψS:ContDiffOn ℝ ∞ Ψ WW:=
    (c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius a Φ (-1) sm aS aiS init grp).2.2.1.mono (fun v hv=>kr (ball_subset_closedBall hv))
 let O:Opens E:=⟨ball z (r/2),isOpen_ball⟩
 have oK:(O:Set E)⊆KK:=ball_subset_closedBall
 have oW:(O:Set E)⊆WW:=oK.trans it
 refine ⟨O,mem_ball_self (half_pos rp),η,hp,?_⟩
 intro ξ
 let f:=fun (ε:ℝ)(y:E)=>(c30rGlobalL Qe s₀ (X₀ ε y))^ξ
 let g:=fun y=>(rawLimit y)^ξ
 obtain ⟨_,_,base⟩:=all ξ []
 have fs(e:Id):ContDiffOn ℝ ∞ (f e.val) Uraw:=fun _ hu=>(base e.val (small e) s₀ h0 _ (KU hu)).2.1.contDiffWithinAt
 have gs:ContDiffOn ℝ ∞ g Uraw:=fun _ hu=>(base (δ/2) ⟨half_pos δp,half_lt_self δp⟩ s₀ h0 _ (KU hu)).2.2.contDiffWithinAt
 have cf(e:Id):ContDiffOn ℝ ∞ (f e.val∘Ψ) WW:=(fs e).comp ψS φU
 have cg:ContDiffOn ℝ ∞ (g∘Ψ) WW:=gs.comp ψS φU
 refine ⟨fun ε he=>(cf ⟨ε,he⟩).mono oW,cg.mono oW,?_⟩
 have rough(n:ℕ):∃C≥0,∀e:Id,∀w∈L,‖iteratedFDeriv ℝ n (f e.val-g) w‖≤C*e.val:=by
   have pricing(k:Fin n→Ix4):∃C≥0,∀ε∈Ioo (0:ℝ) δ,∀w∈L,
       |gncActualOrdinaryWord (List.ofFn k) (f ε) w-gncActualOrdinaryWord (List.ofFn k) g w|≤C*ε:=by
     obtain ⟨C,hC,pr⟩:=all ξ (List.ofFn k)
     exact ⟨C,hC,fun ε he w hw=>(pr ε he s₀ h0 w (KU (LU hw))).1⟩
   choose C zC price using pricing
   refine ⟨∑k,C k,Finset.sum_nonneg (fun k _=>zC k),?_⟩
   intro e w hw
   have sf:ContDiffAt ℝ n (f e.val) w:=((fs e).contDiffAt (Uo.mem_nhds (LU hw))).of_le (by simp)
   have sg:ContDiffAt ℝ n g w:=(gs.contDiffAt (Uo.mem_nhds (LU hw))).of_le (by simp)
   apply scalarFullJetNZ n _ C zC e.val e.property.1.le
   intro k
   rw [iteratedFDeriv_sub_apply sf sg,ContinuousMultilinearMap.sub_apply,Real.norm_eq_abs,scalarErnstWordNZ _ n w sf k,scalarErnstWordNZ _ n w sg k]
   exact price k e.val (small e) w hw
 intro n
 obtain ⟨C,Cp,price⟩:=weightedScalarChangeNZ (fun e:Id=>f e.val-g) Ψ (fun _=>1) WW Uraw KK L isOpen_ball Uo
    (isCompact_closedBall _ _) it ψS contDiffOn_const φU into Subtype.val (fun e=>e.property.1.le)
    (fun e=>(fs e).sub gs) n (fun i _=>rough i)
 obtain ⟨D,bd⟩:=(isCompact_closedBall z (r/2)).bddAbove_image (((ContinuousOn.continuousOn_iteratedFDeriv cg isOpen_ball (by simp : (n:ℕ∞ω)≤∞)).norm).mono it)
 let D₀:=max 0 D
 refine ⟨C+D₀,add_nonneg Cp (le_max_left _ _),?_⟩
 intro ε he w hw
 let e:Id:=⟨ε,he⟩
 have refun : (fun y=>1*(f e.val-g) (Ψ y))=((f ε∘Ψ)-(g∘Ψ)):=by
   funext y;exact one_mul _
 have err:‖iteratedFDeriv ℝ n ((f ε∘Ψ)-(g∘Ψ)) w‖≤C*ε:=by
   have h:=price e w (oK hw);rw [refun] at h;exact h
 have op:0≤D₀:=le_max_left _ _
 refine ⟨err.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right op) he.1.le),?_⟩
 have sf:ContDiffAt ℝ n (f ε∘Ψ) w:=((cf e).contDiffAt (isOpen_ball.mem_nhds (oW hw))).of_le (by simp)
 have sg:ContDiffAt ℝ n (g∘Ψ) w:=(cg.contDiffAt (isOpen_ball.mem_nhds (oW hw))).of_le (by simp)
 rw [iteratedFDeriv_sub_apply sf sg] at err
 calc
   _=‖(iteratedFDeriv ℝ n (f ε∘Ψ) w-iteratedFDeriv ℝ n (g∘Ψ) w)+iteratedFDeriv ℝ n (g∘Ψ) w‖:=by rw [sub_add_cancel];rfl
   _≤_:= (norm_add_le _ _).trans (add_le_add (err.trans (mul_le_of_le_one_right Cp (one e))) ((bd (mem_image_of_mem _ (oK hw))).trans (le_max_right _ _)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_original_Ernst_power_on_one_actual_fixed_alpha_extreme_writer_pays_its_true_model_error_and_all_ambient_derivatives_at_each_original_parameter
