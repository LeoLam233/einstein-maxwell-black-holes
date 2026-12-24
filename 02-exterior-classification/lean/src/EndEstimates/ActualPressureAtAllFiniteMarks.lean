import C30RTod6UnequalPositiveUnits
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)

def c30rTod6TruePhysicalGraphPressureFamily (Q:Cov2)(p:E)(L:ℝ):Prop:=
 let q:SpaceModel:=(actualAxisRepack p).2
 ∀ μ ν:ℝ, 0<μ → 0<ν →
 ∀ u:SpaceModel→ℝ, ∀ k:ℝ,0≤k→k<1→(∀ᶠ x in 𝓝 q, |u x|≤k*|x 0|)→
 let G:=c30rTod6TrueScaledRegularPull μ ν Q
 let J:=actualGraphFullJetDisplay u q
 let a:=fderiv ℝ u q (endUnitAxis 0)
 u q=0 ∧ |a|≤k ∧ actualGraphNativeFullJetPressure G J=(1-a^2)/(L*μ*ν) ∧
 0<(1-k^2)/(L*μ*ν) ∧ (1-k^2)/(L*μ*ν) ≤ actualGraphNativeFullJetPressure G J

private theorem c30rTod6_native_cost_at_measured_origin
 (Q:Cov2)(p:E)(p0:p 0=0)(p1:p 1=0)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(v:Ω)(l L:ℝ)(hl:0≤l)
 (sy:∀a b,γ a b=γ b a)(po:∀a,a≠0→0<γ a a)
 (axis:c30rTod6PhysicalAxisReceipt (Q p) γ v l L):c30rTod6TruePhysicalGraphPressureFamily Q p L:=by
 let q:SpaceModel:=(actualAxisRepack p).2
 intro μ ν mup nup u k kn kt trace
 have q0:q 0=0:=p1
 have e:actualAxisRepack.symm (0,q)=p:=by
   have r:(0,q)=actualAxisRepack p:=by
     apply Prod.ext
     · exact p0.symm
     · rfl
   rw [r,actualAxisRepack.symm_apply_apply]
 have za:c30rTod6PhysicalAxisReceipt (Q (actualAxisRepack.symm (0,q))) γ v l L:=by rw [e];exact axis
 exact c30rTod6_unequal_original_regular_end_supplies_its_exact_pressure_and_floor Q q q0 μ ν mup nup γ v l L hl sy po
   za u k kn kt trace
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_ordinary_actual_deformed_signed_face_pays_its_own_physical_pressure_for_every_pair_of_positive_rulers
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
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v:=physicalSharpArmAxis (W.vel p)
 let L:=c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)
 c30rTod6TruePhysicalGraphPressureFamily h p L ∧
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro K J i
 obtain ⟨A,W,U,pu,sub,rev,field⟩:=c30rTod6_ordinary_same_physical_regular_timelike_room adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 refine ⟨A,W,U,pu,sub,rev,?_⟩
 intro s hs h γ v L
 obtain ⟨axis,_,inv,physical⟩:=field s hs
 obtain ⟨_,_,_,_,_,_,sym⟩:=A.form
 have sy(a b:Ω):γ a b=γ b a:=by
   change chartB A.G p (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G p (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
   rw [chartB_eval,chartB_eval,Finset.sum_comm]
   congr 1;funext j;apply Finset.sum_congr rfl;intro k _
   rw [sym p k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 have po:=(c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 refine ⟨?_,inv,physical⟩
 exact c30rTod6_native_cost_at_measured_origin h p (by simp [p,c30rTod5LiftArmScreen,eAxis]) (by simp [p,c30rTod5LiftArmScreen,eAxis]) γ v _ L (div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])) sy po axis

theorem c30rTod6_mixed_actual_deformed_signed_face_pays_its_own_physical_pressure_for_every_pair_of_positive_rulers
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let p:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (W.vel p)
 let L:=c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)
 c30rTod6TruePhysicalGraphPressureFamily h p L ∧
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z):=by
 classical
 intro p
 obtain ⟨U,pu,sub,rev,field⟩:=c30rTod6_mixed_same_physical_regular_timelike_room H G adm Qe κ T a d gt dp i A W ret
 refine ⟨U,pu,sub,rev,?_⟩
 intro s hs h γ v L
 obtain ⟨axis,_,inv,physical⟩:=field s hs
 have pos:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ A
 refine ⟨?_,inv,physical⟩
 exact c30rTod6_native_cost_at_measured_origin h p (by simp [p,c30rTod5LiftArmScreen,eAxis]) (by simp [p,c30rTod5LiftArmScreen,eAxis]) γ v _ L
  (div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])) (pos.2.1 i A.center) pos.2.2 axis

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_ordinary_actual_deformed_signed_face_pays_its_own_physical_pressure_for_every_pair_of_positive_rulers
#print axioms EMClassification.C30RSeatEnds.c30rTod6_mixed_actual_deformed_signed_face_pays_its_own_physical_pressure_for_every_pair_of_positive_rulers
