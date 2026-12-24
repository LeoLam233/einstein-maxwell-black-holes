import C30RTod6ActualPressureAtAllFiniteMarks
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ

/-- The actual axis scale computed from the original field varies continuously, 
including both endpoint parameters, and stays positive. No system of chart bounds is assumed. -/
theorem c30rTod6_physical_axis_scale_continuous_positive_whole_deformation
 (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(el ma tw:ℝ)(hy:0≤γ Y Y):
 ContinuousOn (fun s:ℝ=>c30rTod6ActualAxisScale s γ Y el ma tw) (Icc 0 1) ∧
 ∀s∈Icc (0:ℝ) 1,0<c30rTod6ActualAxisScale s γ Y el ma tw:=by
 let f:ℝ:= -γ Y Y
 let u:ℝ:=(1-f+el^2+ma^2)/2
 let q:=fun s:ℝ=>1-((1-s)/(1+s))*f
 let D:=fun s:ℝ=>(u+s*(1-u))^2+((s-1)*tw/2)^2
 have hf:f≤0:=neg_nonpos.mpr hy
 have hu:1/2≤u:=by dsimp only [u];nlinarith [sq_nonneg el,sq_nonneg ma]
 have qpos(s:ℝ)(hs:s∈Icc (0:ℝ) 1):0<q s:=by
   have l:0≤(1-s)/(1+s):=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
   dsimp only [q];linarith [mul_nonpos_of_nonneg_of_nonpos l hf]
 have dpos(s:ℝ)(hs:s∈Icc (0:ℝ) 1):0<D s:=by
   have a:1/2≤u+s*(1-u):=by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hu),hs.1]
   have a':0<u+s*(1-u):=by linarith
   dsimp only [D]
   exact add_pos_of_pos_of_nonneg (sq_pos_of_pos a') (sq_nonneg _)
 have dcont:Continuous D:=by dsimp only [D];fun_prop
 constructor
 · intro s hs
   have den:1+s≠0:=by linarith [hs.1]
   have lcont:ContinuousAt (fun r:ℝ=>(1-r)/(1+r)) s:=
     (continuous_const.sub continuous_id).continuousAt.div (continuous_const.add continuous_id).continuousAt den
   have qcont:ContinuousAt q s:=continuousAt_const.sub (lcont.mul continuousAt_const)
   have quot:ContinuousAt (fun r=>D r/q r) s:=dcont.continuousAt.div qcont (qpos s hs).ne'
   have rpos:0<D s/q s:=div_pos (dpos s hs) (qpos s hs)
   exact ((quot.rpow_const (Or.inl rpos.ne')).mul dcont.continuousAt).continuousWithinAt
 · intro s hs
   exact mul_pos (Real.rpow_pos_of_pos (div_pos (dpos s hs) (qpos s hs)) _) (dpos s hs)

def c30rTod6UniformTrueSignedGraphPressure (Q:ℝ→Cov2)(p:E):Prop:=
 ∀ k cap:ℝ,0≤k→k<1→0<cap→∃δ:ℝ,0<δ ∧ ∀s∈Icc (0:ℝ) 1,∀ μ ν:ℝ,0<μ→0<ν→μ*ν≤cap→
 ∀u:SpaceModel→ℝ,(∀ᶠ x in 𝓝 (actualAxisRepack p).2, |u x|≤k*|x 0|)→
 δ≤actualGraphNativeFullJetPressure (c30rTod6TrueScaledRegularPull μ ν (Q s))
     (actualGraphFullJetDisplay u (actualAxisRepack p).2)

/-- One positive margin works for the whole original deformation, all admissible real
graphs and even all unequal null rulers with bounded product. Its size follows from
the physical Ernst scale and the actual measured trace, not a separately supplied pressure. -/
theorem c30rTod6_one_real_axis_margin_for_all_parameters_and_all_bounded_ruler_products
 (Q:ℝ→Cov2)(p:E)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(el ma tw:ℝ)(hy:0≤γ Y Y)
 (field:∀s∈Icc (0:ℝ) 1,c30rTod6TruePhysicalGraphPressureFamily (Q s) p (c30rTod6ActualAxisScale s γ Y el ma tw)):
 c30rTod6UniformTrueSignedGraphPressure Q p:=by
 let L:=fun s:ℝ=>c30rTod6ActualAxisScale s γ Y el ma tw
 obtain ⟨lc,lp⟩:=c30rTod6_physical_axis_scale_continuous_positive_whole_deformation γ Y el ma tw hy
 obtain ⟨b,hb,bmax⟩:=(isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn (f:=L) ⟨0,by simp⟩ lc
 have bpos:0<L b:=lp b hb
 intro k cap kn kt cp
 have numer:0<1-k^2:=by nlinarith [mul_pos (sub_pos.mpr kt) (show 0<1+k by linarith)]
 refine ⟨(1-k^2)/(L b*cap),div_pos numer (mul_pos bpos cp),?_⟩
 intro s hs μ ν mup nup units u trace
 have scale:0<L s:=lp s hs
 have case₀:=field s hs μ ν mup nup u k kn kt trace
 have floor:(1-k^2)/(L s*μ*ν) ≤ actualGraphNativeFullJetPressure (c30rTod6TrueScaledRegularPull μ ν (Q s))
      (actualGraphFullJetDisplay u (actualAxisRepack p).2):=case₀.2.2.2.2
 have sb:L s≤L b:=bmax hs
 have left:0<L s*μ*ν:=mul_pos (mul_pos scale mup) nup
 have right:0<L b*cap:=mul_pos bpos cp
 have den:L s*μ*ν≤L b*cap:=by
   rw [mul_assoc]
   exact mul_le_mul sb units (mul_pos mup nup).le bpos.le
 exact le_trans ((div_le_div_iff₀ right left).mpr (mul_le_mul_of_nonneg_left den numer.le)) floor
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_ordinary_original_finite_face_has_a_uniform_measured_pressure_margin_through_its_entire_deformation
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
 c30rTod6UniformTrueSignedGraphPressure (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) p ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold 𝓘(ℝ,Ω) ∞ ↥c.val:=model.2.1
 intro K J i
 obtain ⟨A,W,U,pu,sub,rev,field⟩:=c30rTod6_ordinary_actual_deformed_signed_face_pays_its_own_physical_pressure_for_every_pair_of_positive_rulers adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v:=physicalSharpArmAxis (W.vel p)
 have pos:=(c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 refine ⟨A,W,U,pu,sub,rev,?_,?_⟩
 · have hy:0≤γ v v:=by
     by_cases hv:v=0
     · simp [hv]
     · exact (pos v hv).le
   exact c30rTod6_one_real_axis_margin_for_all_parameters_and_all_bounded_ruler_products _ p γ v
     (W.electric p) (W.magnetic p) (W.twist p) hy (fun s hs=>(field s hs).1)
 · intro s hs;exact (field s hs).2

theorem c30rTod6_mixed_original_finite_face_has_a_uniform_measured_pressure_margin_through_its_entire_deformation
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let p:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 c30rTod6UniformTrueSignedGraphPressure (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) p ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z):=by
 classical
 intro p
 obtain ⟨U,pu,sub,rev,field⟩:=c30rTod6_mixed_actual_deformed_signed_face_pays_its_own_physical_pressure_for_every_pair_of_positive_rulers H G adm Qe κ T a d gt dp i A W ret
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (W.vel p)
 have pos:=(c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ A).2.2
 refine ⟨U,pu,sub,rev,?_,?_⟩
 · have hy:0≤γ v v:=by
     by_cases hv:v=0
     · simp [hv]
     · exact (pos v hv).le
   exact c30rTod6_one_real_axis_margin_for_all_parameters_and_all_bounded_ruler_products _ p γ v
     (W.electric p) (W.magnetic p) (W.twist p) hy (fun s hs=>(field s hs).1)
 · intro s hs;exact (field s hs).2

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_physical_axis_scale_continuous_positive_whole_deformation
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_real_axis_margin_for_all_parameters_and_all_bounded_ruler_products
#print axioms EMClassification.C30RSeatEnds.c30rTod6_ordinary_original_finite_face_has_a_uniform_measured_pressure_margin_through_its_entire_deformation
#print axioms EMClassification.C30RSeatEnds.c30rTod6_mixed_original_finite_face_has_a_uniform_measured_pressure_margin_through_its_entire_deformation
