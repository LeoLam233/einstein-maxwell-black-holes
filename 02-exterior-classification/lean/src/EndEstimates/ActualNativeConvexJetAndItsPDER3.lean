import C30RTod6ActualOpenSignedPressureChamber
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace ContinuousLinearMap
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
local notation "MP" => Matrix Ix4 Ix4 ℝ

/-- The true graph conormal, including its angular components, on the very same
regular 4D metric and native PDE jet; no chart-wise coercion of the graph or metric. -/
theorem c30rTod6_same_native_full_pressure_is_the_real_regular_signed_conormal
 (Q:Cov2)(μ ν:ℝ)(J:ActualGraphFullJet)
 (sy:∀z,(Q z).transpose=Q z):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let p:=actualGraphNativeFullJetEvent J
 actualGraphNativeFullJetPressure (c30rTod6TrueScaledRegularPull μ ν Q) J=
 c30rTod6MeasuredGraphPrice (c30rTod6LoadedRegularGram μ ν (Q (F p))) (J.2.2 0) (J.2.2 1,J.2.2 2):=by
 classical
 intro F p
 let G:=c30rTod6TrueScaledRegularPull μ ν Q
 have sym:(G p).transpose=G p:=by
   dsimp only [G];rw [c30rTod6_true_regular_pull_at_original_point]
   simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sy,Matrix.mul_assoc]
 have si:((G p)⁻¹).transpose=(G p)⁻¹:=by rw [Matrix.transpose_nonsing_inv,sym]
 have h:=actualFilling_true_pressure_same_full_conormal_quadratic G (fun _ i=>J.2.2 i) p si
 have e:actualFillingTimeGraphConormal (fun i=>J.2.2 i)=(![1,-J.2.2 0,-J.2.2 1,-J.2.2 2]:Ix4→ℝ):=by funext i;fin_cases i <;> rfl
 change stationaryGraphPressure G (fun _ i=>J.2.2 i) p=_
 dsimp only at h
 rw [e] at h
 rw [h]
 change _=c30rTod6MeasuredGraphPrice (c30rTod6LoadedRegularGram μ ν (Q (c30rTod6PhysicalNullRelabel μ ν p))) _ _
 rw [c30rTod6_whole_signed_pressure_uses_the_actual_unequal_coordinate_pull]
 rfl

def c30rTod6RulerAngleEvent (q:(ℝ×ℝ)×(E×Ω)):E×Ω:=(c30rTod6PhysicalNullRelabel q.1.1 q.1.2 q.2.1,q.2.2)

private theorem actual_rulers_and_event_are_jointly_continuous:Continuous c30rTod6RulerAngleEvent:=by
 change Continuous (fun q:(ℝ×ℝ)×(E×Ω)=>(c30rTod6PhysicalNullRelabel q.1.1 q.1.2 q.2.1,q.2.2))
 apply Continuous.prodMk _ (continuous_snd.comp continuous_snd)
 simp only [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
   ContinuousLinearMap.smulRight_apply]
 fun_prop

/-- Compact positive ruler pairs merely change the units; an actual shared ball
of regular events and angular derivatives is still inside the physical room and
in the very same positive pressure chamber for all of them. -/

private theorem c30rTod6_compact_parameter_contains_a_common_metric_ball
 {α β:Type*}[TopologicalSpace α][PseudoMetricSpace β](K:Set α)(x:β)(V:Set (α×β))
 (kc:IsCompact K)(vo:IsOpen V)(atx:∀t∈K,(t,x)∈V):
 ∃r>0,∀t∈K,∀y∈Metric.ball x r,(t,y)∈V:=by
 have xcompact:IsCompact ({x}:Set β):=isCompact_singleton
 have incl:K×ˢ({x}:Set β)⊆V:=by
   rintro ⟨t,y⟩ ⟨tk,yx⟩
   have e:y=x:=Set.mem_singleton_iff.mp yx
   rw [e]
   exact atx t tk
 obtain ⟨T,W,_,wo,KT,xW,TW⟩:=generalized_tube_lemma kc xcompact vo incl
 have hx:x∈W:=xW (Set.mem_singleton x)
 obtain ⟨r,rp,br⟩:=Metric.mem_nhds_iff.mp (wo.mem_nhds hx)
 refine ⟨r,rp,?_⟩
 intro t tk y yb
 exact TW (show (t,y)∈T×ˢW from ⟨KT tk,br yb⟩)

private theorem c30rTod6_ruler_fixes_its_center_at_zero_angular_derivative
 (t:ℝ×ℝ)(p:E)(p0:p 0=0)(p1:p 1=0):
 c30rTod6RulerAngleEvent (t,(p,(0:Ω)))=(p,(0:Ω)):=by
 apply Prod.ext
 · change c30rTod6PhysicalNullRelabel t.1 t.2 p=p
   exact c30rTod6_true_positive_units_fix_angular_zero t.1 t.2 p p0 p1
 · rfl

private theorem actual_rulers_keep_one_uniform_signed_event_ball
 (p:E)(p0:p 0=0)(p1:p 1=0)(U:Opens E)(pu:p∈U)(Z:Opens (E×Ω))(pz:(p,(0:Ω))∈Z)
 (lo hi:ℝ):
 ∃r>0,∀μ∈Icc lo hi,∀ν∈Icc lo hi,∀z:E,∀b:Ω,(z,b)∈ball (p,0) r→
 c30rTod6PhysicalNullRelabel μ ν z∈U ∧ (c30rTod6PhysicalNullRelabel μ ν z,b)∈Z:=by
 let K:Set (ℝ×ℝ):=Icc lo hi×ˢIcc lo hi
 let O:Set (E×Ω):=Prod.fst ⁻¹' (U:Set E) ∩ (Z:Set (E×Ω))
 let V:Set ((ℝ×ℝ)×(E×Ω)):=c30rTod6RulerAngleEvent ⁻¹' O
 have ko:IsCompact K:=isCompact_Icc.prod isCompact_Icc
 have oo:IsOpen O:=(U.isOpen.preimage continuous_fst).inter Z.isOpen
 have vo:IsOpen V:=oo.preimage actual_rulers_and_event_are_jointly_continuous
 have hCenter:(p,(0:Ω))∈O:=⟨pu,pz⟩
 have atx(t:ℝ×ℝ)(_ht:t∈K):(t,(p,(0:Ω)))∈V:=by
   change c30rTod6RulerAngleEvent (t,(p,(0:Ω)))∈O
   rw [c30rTod6_ruler_fixes_its_center_at_zero_angular_derivative t p p0 p1]
   exact hCenter
 obtain ⟨r,rp,ballV⟩:=c30rTod6_compact_parameter_contains_a_common_metric_ball K (p,(0:Ω)) V ko vo atx
 refine ⟨r,rp,?_⟩
 intro μ hm ν hn z b zb
 have tK:(μ,ν)∈K:=⟨hm,hn⟩
 have here:((μ,ν),(z,b))∈V:=ballV (μ,ν) tK (z,b) zb
 change c30rTod6PhysicalNullRelabel μ ν z∈U ∧ (c30rTod6PhysicalNullRelabel μ ν z,b)∈Z at here
 exact here

def c30rTod6NativeJetAxis (i:Ix3):ActualGraphFullJet→L[ℝ]ℝ:=
 (PiLp.proj 2 (fun _:Ix3=>ℝ) i).comp
 ((ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp (ContinuousLinearMap.snd ℝ SpaceModel (ℝ×SpaceModel)))

def c30rTod6NativeJetEventAndAngularSlopes:ActualGraphFullJet→L[ℝ](E×Ω):=
 let t:ActualGraphFullJet→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ SpaceModel).comp (ContinuousLinearMap.snd ℝ SpaceModel (ℝ×SpaceModel))
 let x:ActualGraphFullJet→L[ℝ]SpaceModel:=ContinuousLinearMap.fst ℝ SpaceModel (ℝ×SpaceModel)
 (actualAxisRepack.symm.toContinuousLinearMap.comp (t.prod x)).prod
    ((c30rTod6NativeJetAxis 1).prod (c30rTod6NativeJetAxis 2))

private theorem original_scaled_regular_columns_det (μ ν:ℝ):
 (c30rTod6UnequalRegularColumns μ ν).det=2*μ*ν:=by
 have hz:(![0,0,0,1]:Fin 4→ℝ) (Fin.succAbove (1:Fin 4) (2:Fin 3))=1:=by rfl
 simp [c30rTod6UnequalRegularColumns,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,hz]
 <;> ring

private theorem true_scaled_regular_native_coefficient_data (Q:Cov2)(U:Set E)(μ ν:ℝ)
 (posu:0<μ)(posv:0<ν)(smooth:∀i j,ContDiffOn ℝ ∞ (fun z=>Q z i j) U)(negdet:∀z∈U,(Q z).det<0):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6TrueScaledRegularPull μ ν Q
 (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) (F ⁻¹' U)) ∧ (∀z∈(F ⁻¹' U),(G z).det<0):=by
 classical
 intro F G
 let P:=c30rTod6UnequalRegularColumns μ ν
 have sc(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>Q (F z) i j) (F ⁻¹' U):=(smooth i j).comp F.contDiff.contDiffOn (fun _ h=>h)
 constructor
 · intro i j
   change ContDiffOn ℝ ∞ (fun z=>c30rTod6TrueScaledRegularPull μ ν Q z i j) _
   simp only [c30rTod6_true_regular_pull_at_original_point,Matrix.mul_apply]
   apply ContDiffOn.sum;intro k _
   apply ContDiffOn.mul _ contDiffOn_const
   apply ContDiffOn.sum;intro l _
   exact contDiffOn_const.mul (sc l k)
 · intro z hz
   change (c30rTod6TrueScaledRegularPull μ ν Q z).det<0
   rw [c30rTod6_true_regular_pull_at_original_point,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,original_scaled_regular_columns_det]
   exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (negdet _ hz)) (by positivity)

/-- One open convex domain in the literal (space,height,three slopes) variables.
The true tilted nonstationary flux and its time-source are smooth there for all
deformations and both positive unit changes, at every old physical axis jet
with the measured subnull meridian range. -/
def c30rTod6NativeFullCoefficientChamber (Q:ℝ→Cov2)(p:E)(U:Opens E):Prop:=
 ∀ lo hi k:ℝ,0<lo→lo≤hi→0≤k→k<1→∃δ>0,∃O:Opens ActualGraphFullJet,Convex ℝ (O:Set ActualGraphFullJet) ∧
 (∀J:ActualGraphFullJet,actualGraphNativeFullJetEvent J=p→J.2.2 1=0→J.2.2 2=0→|J.2.2 0|≤k→J∈O) ∧
 ∀s∈Icc (0:ℝ) 1,∀μ∈Icc lo hi,∀ν∈Icc lo hi,
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6TrueScaledRegularPull μ ν (Q s)
 MapsTo (fun J=>F (actualGraphNativeFullJetEvent J)) O U ∧
 (∀J∈O,δ<actualGraphNativeFullJetPressure G J) ∧
 (∀i,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O) ∧
 ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) O

theorem c30rTod6_the_signed_physical_chamber_supplies_the_genuine_PDE_its_own_uniform_open_convex_full_jet_room
 (Q:ℝ→Cov2)(p:E)(p0:p 0=0)(p1:p 1=0)(U:Opens E)(pu:p∈U)
 (data:∀s∈Icc (0:ℝ) 1,(∀i j,ContDiffOn ℝ ∞ (fun z=>Q s z i j) U)∧(∀z,(Q s z).transpose=Q s z)∧(∀z∈U,(Q s z).det<0))
 (raw:c30rTod6OpenPhysicalChamber Q p):c30rTod6NativeFullCoefficientChamber Q p U:=by
 classical
 intro lo hi k lpos lr kn k1
 let k':=(k+1)/2
 have lt:k<k':=by dsimp [k'];linarith
 obtain ⟨δ,dp,Z,pz,press⟩:=raw lo hi k' lpos lr (kn.trans lt.le) (by dsimp [k'];linarith)
 obtain ⟨r,rp,R⟩:=actual_rulers_keep_one_uniform_signed_event_ball p p0 p1 U pu Z pz lo hi
 let B:=c30rTod6NativeJetEventAndAngularSlopes
 let a:=c30rTod6NativeJetAxis 0
 let O:Opens ActualGraphFullJet:=⟨(B ⁻¹' ball (p,(0:Ω)) r) ∩ (a ⁻¹' Ioo (-k') k'),
  (isOpen_ball.preimage B.continuous).inter (isOpen_Ioo.preimage a.continuous)⟩
 refine ⟨δ,dp,O,((convex_ball (p,(0:Ω)) r).linear_preimage B.toLinearMap).inter
       ((convex_Ioo (-k') k').linear_preimage a.toLinearMap),?_,?_⟩
 · intro J hj j1 j2 ja
   have hB:B J=(p,(0:Ω)):=by
     change (actualGraphNativeFullJetEvent J,(J.2.2 1,J.2.2 2))=(p,(0:Ω))
     rw [hj,j1,j2];rfl
   exact ⟨show B J∈Metric.ball (p,0) r from by rw [hB];exact Metric.mem_ball_self rp,
       show -k'<J.2.2 0 ∧ J.2.2 0<k' from ⟨by linarith [(abs_le.mp ja).1],(abs_le.mp ja).2.trans_lt lt⟩⟩
 · intro s hs μ hm ν hn F G
   have both(J:ActualGraphFullJet)(j:J∈O):
      F (actualGraphNativeFullJetEvent J)∈U ∧ (F (actualGraphNativeFullJetEvent J),(J.2.2 1,J.2.2 2))∈Z:=by
     have jb:B J∈Metric.ball (p,(0:Ω)) r:=j.1
     change (actualGraphNativeFullJetEvent J,(J.2.2 1,J.2.2 2))∈Metric.ball (p,(0:Ω)) r at jb
     exact R μ hm ν hn (actualGraphNativeFullJetEvent J) (J.2.2 1,J.2.2 2) jb
   have event:MapsTo (fun J=>F (actualGraphNativeFullJetEvent J)) O U:=fun J j=>(both J j).1
   have price(J:ActualGraphFullJet)(j:J∈O):δ<actualGraphNativeFullJetPressure G J:=by
     rw [c30rTod6_same_native_full_pressure_is_the_real_regular_signed_conormal (Q s) μ ν J (data s hs).2.1]
     exact press s hs μ hm ν hn _ ⟨j.2.1.le,j.2.2.le⟩ _ _ (both J j).2
   have read:=true_scaled_regular_native_coefficient_data (Q s) U μ ν (lpos.trans_le hm.1) (lpos.trans_le hn.1) (data s hs).1 (data s hs).2.2
   exact ⟨event,price,actualGraph_the_true_tilted_frozen_flux_and_lower_time_source_are_smooth_on_its_own_admissible_full_jet G (F ⁻¹' (U:Set E)) O read.1 read.2 event (fun J j=>dp.trans (price J j))⟩

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_ordinary_same_positive_gravity_physical_end_pays_all_native_smooth_tilted_flux_coefficients_on_one_uniform_convex_full_jet_tube
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,∃W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A,
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 c30rTod6NativeFullCoefficientChamber (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) p U ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold 𝓘(ℝ,Ω) ∞ ↥c.val:=model.2.1
 intro K J i
 obtain ⟨A,W,U,pu,sub,rev,field,_⟩:=every_genuine_positive_gravity_ordinary_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v:=physicalSharpArmAxis (W.vel p)
 obtain ⟨_,_,_,_,_,_,sym⟩:=A.form
 have sy(a b:Ω):γ a b=γ b a:=by
   change chartB A.G p (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G p (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
   rw [chartB_eval,chartB_eval,Finset.sum_comm]
   congr 1;funext j;apply Finset.sum_congr rfl;intro k _
   rw [sym p k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 have po:=(c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 have both:=the_same_actual_ordinary_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
 refine ⟨A,W,U,pu,sub,rev,?_,?_⟩
 · have zero:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
   have p0:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
   have p1:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
   apply c30rTod6_the_signed_physical_chamber_supplies_the_genuine_PDE_its_own_uniform_open_convex_full_jet_room _ p p0 p1 U pu
   · intro s hs
     exact ⟨(field s hs).1,(field s hs).2.1,fun z hz=>((field s hs).2.2.2.1 z hz).1⟩
   apply c30rTod6_actual_signed_chamber_margin_from_its_physical_center_and_joint_values _ p γ v (fun s=>c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)) sy po
   · intro s hs
     exact c30rTod6_actual_blended_metric_jointly_continuous_at_its_angular_axis W.g s p zero (fun j l=>(W.signed s hs p (sub pu) j l).continuousAt) (both s hs).2.1
   · intro s hs
     rw [(field s hs).2.2.2.2.1 p pu p0.ge p1.ge]
     exact c30rTod6_actual_ordinary_regular_axis_coefficients Qe adm A W s hs
 · intro s hs;exact ⟨(field s hs).2.2.1,(field s hs).2.2.2.2.2.1⟩


theorem c30rTod6_mixed_same_positive_gravity_physical_end_pays_all_native_smooth_tilted_flux_coefficients_on_one_uniform_convex_full_jet_tube
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let p:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 c30rTod6NativeFullCoefficientChamber (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) p U ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z):=by
 classical
 intro p
 obtain ⟨U,pu,sub,rev,field,_⟩:=the_same_true_normal_chart_at_every_actual_fully_or_partly_attained_positive_gravity_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat H G adm Qe κ T a d gt dp i A W ret
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (W.vel p)
 have old:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ A
 have sy:=old.2.1 i A.center
 have po:=old.2.2
 have both:=the_same_actual_mixed_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
 refine ⟨U,pu,sub,rev,?_,?_⟩
 · have zero:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
   have p0:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
   have p1:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
   apply c30rTod6_the_signed_physical_chamber_supplies_the_genuine_PDE_its_own_uniform_open_convex_full_jet_room _ p p0 p1 U pu
   · intro s hs
     exact ⟨(field s hs).1,(field s hs).2.1,fun z hz=>((field s hs).2.2.2.1 z hz).1⟩
   apply c30rTod6_actual_signed_chamber_margin_from_its_physical_center_and_joint_values _ p γ v (fun s=>c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)) sy po
   · intro s hs
     exact c30rTod6_actual_blended_metric_jointly_continuous_at_its_angular_axis W.g s p zero (fun j l=>(W.signed s hs p (sub pu) j l).continuousAt) (both s hs).2.1
   · intro s hs
     rw [(field s hs).2.2.2.2.1 p pu p0.ge p1.ge]
     exact c30rTod6_actual_mixed_regular_axis_coefficients Qe adm A W s hs
 · intro s hs;exact ⟨(field s hs).2.2.1,(field s hs).2.2.2.2.2.1⟩


end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_ordinary_same_positive_gravity_physical_end_pays_all_native_smooth_tilted_flux_coefficients_on_one_uniform_convex_full_jet_tube
#print axioms EMClassification.C30RSeatEnds.c30rTod6_mixed_same_positive_gravity_physical_end_pays_all_native_smooth_tilted_flux_coefficients_on_one_uniform_convex_full_jet_tube
