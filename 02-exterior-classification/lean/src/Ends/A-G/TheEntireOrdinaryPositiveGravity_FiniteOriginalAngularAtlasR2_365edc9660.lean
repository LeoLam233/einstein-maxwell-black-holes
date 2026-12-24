import C30RSeatEndsTheActualStationarySharpDeformationOfAnOriginalPositiveWedgePaysEveryDesiredRindlerRatioOfItsPhysicalTimeZeroSectionWithOneWidthForAllParameters
import C30RSeatEndsTheActualZeroTimeEventOfTheOrdinaryPositiveGravityClockUsesItsPreciseConstantRatioOnTheOriginalTwoGaussianAxesAndItsActualSpatialLabelR2
import C30RSeatEndsEachOriginalOrdinarySharpRindlerRoomCarriesItsActualStationaryReturnInTheSameGaussianWriterBeforeItsPhysicalTimeZeroRatioIsRead
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


private theorem sameTranslates {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(s t:ℝ)
 (X:E→M)(z:E)(sm:ContMDiffAt STModel STModel ∞ X z)(out:X z∈H.outside):
 restMassActualNativeSpacetimeTensorPull ((H.flow.eval t)∘X) (c30rGlobalSharpTensor Q s) z=
 restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z:=by
 funext j k
 change c30rGlobalSharpTensor Q s (H.flow.eval t (X z)) (mfderiv STModel STModel ((H.flow.eval t)∘X) z (eAxis j)) (mfderiv STModel STModel ((H.flow.eval t)∘X) z (eAxis k))=_
 rw [mfderiv_comp z ((H.metric_stationary t).1.mdifferentiable (by simp) _) (sm.mdifferentiableAt (by simp))]
 exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter Q s t (X z) out _ _

local notation "PC" => 𝓘(ℝ,Ω)
def OriginalFiniteFullSharpOrdinaryRindlerFamilyAtItsExactSourceAndAllRealTimes
 [ChartedSpace Ω C](H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (Qe:ActualNormalizedErnstPotentials H)(J:ℝ→ℝ×C→M)(κ T:ℝ):Prop:=
 let μ:=Real.sqrt (κ/2)
 let dir:=μ • eAxis 0+μ⁻¹ • eAxis 1
 ∃(A:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)(B:∀i:C,OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i))
  (N:Finset C)(δ:ℝ),0<δ ∧ (∀y,∃i∈N,y∈(B i).near) ∧
  (∀i∈N,∀y∈(B i).near,∀b:ℝ,Real.exp (-b)<δ→
    let z:=c30rTod5LiftArmScreen ((chartAt Ω i) y)+Real.exp (-b) • dir
    z∈(B i).O ∧ actualArmSpacetimeRead J κ i z=J ((κ/2)*Real.exp (-b)^2) (-((2*b-Real.log (κ/2))/(2*κ)),y) ∧
    ∀s∈Icc (0:ℝ) 1,∀t:ℝ,(B i).g s z=restMassActualNativeSpacetimeTensorPull ((H.flow.eval t)∘actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z) ∧
  ∀I:List Ix4,∀j k:Ix4,∃L≥0,∀i∈N,∀s∈Icc (0:ℝ) 1,∀y∈(B i).K,∀r∈Icc (0:ℝ) δ,
    let m:ℝ:=((actualFaceBoostExponent j+actualFaceBoostExponent k:ℤ):ℝ)
    let u:=originalMixedPhysicalCoframeWord κ m I (fun z=>(B i).g s z j k)
    let z:=y+r • dir
    (actualGraphFaceMetricSign j*actualGraphFaceMetricSign k=1→|u z-u y|≤L*r^2) ∧
    (actualGraphFaceMetricSign j*actualGraphFaceMetricSign k≠1→|u z|≤L*r)

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem the_complete_actual_ordinary_positive_gravity_end_pays_uniform_sharp_metric_prices_on_its_genuine_zero_time_slice_and_every_stationary_translate_at_its_correct_material_normal_ratio
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 OriginalFiniteFullSharpOrdinaryRindlerFamilyAtItsExactSourceAndAllRealTimes H adm Qe J κ T:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 intro Q J
 choose A foot act ret getB using every_actual_ordinary_positive_gravity_end_keeps_its_original_stationary_motion_and_real_period_on_the_identical_sharp_material_room adm Qe qa qb qψ R c up T tp D ch u V N κ kp model
 let B(i:↥c.val):OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i):=Classical.choice (getB i)
 let μ:=Real.sqrt (κ/2)
 let dir:=μ • eAxis 0+μ⁻¹ • eAxis 1
 let X(i:↥c.val):=actualArmSpacetimeRead J κ i
 let a:=Real.exp (κ*T)
 have one(i:↥c.val):∃w>0,(∀y∈(B i).K,∀r∈Icc (0:ℝ) w,y+r • dir∈(B i).O) ∧
   ∀I:List Ix4,∀j k:Ix4,let m:ℝ:=((actualFaceBoostExponent j+actualFaceBoostExponent k:ℤ):ℝ)
   let U:=fun s:ℝ=>originalMixedPhysicalCoframeWord κ m I (fun z=>(B i).g s z j k)
   ∃L≥0,∀s∈Icc (0:ℝ) 1,∀y∈(B i).K,∀r∈Icc (0:ℝ) w,let z:=y+r • dir
     (actualGraphFaceMetricSign j*actualGraphFaceMetricSign k=1→|U s z-U s y|≤L*r^2) ∧
     (actualGraphFaceMetricSign j*actualGraphFaceMetricSign k≠1→|U s z|≤L*r):=by
   have inside:(B i).K⊆(B i).O:=fun y ky=>by simpa using (B i).inside y ky 0 ⟨le_rfl,(B i).pos.le⟩
   exact the_genuine_positive_stationary_wedge_and_jointly_smooth_deformation_give_one_fixed_normal_ratio_its_own_all_parameter_all_order_rindler_prices H Qe (X i) κ (orientedStationaryTime up T) a μ μ⁻¹ (Real.one_lt_exp_iff.mpr (mul_pos kp tp)) (B i).O
     (fun z hz za zb=>let h:=(A i).raw z ((B i).domain hz) za zb; ⟨h.1.1,h.2.1⟩)
     (fun z hz _ za zb=>by rw [gnc_actual_four_quadrant_boost_is_same_linear_map a z];exact ret i z ((B i).domain hz) za zb)
     (B i).g (B i).signed (B i).physical (B i).K (B i).compact_foot inside (B i).origin
 choose w wp stay word using one
 obtain ⟨F,cover⟩:=isCompact_univ.elim_finite_subcover (fun i:↥c.val=>(B i).near) (fun i=>(B i).open_near) (fun y _=>mem_iUnion.mpr ⟨y,(B y).center⟩)
 have low(L:Finset ↥c.val):∃δ>0,∀i∈L,δ≤w i:=by
   induction L using Finset.induction_on with
   | empty=>exact ⟨1,zero_lt_one,by simp⟩
   | @insert i L ni ih=>
     obtain ⟨δ,dp,b⟩:=ih
     refine ⟨min δ (w i),lt_min dp (wp i),?_⟩
     intro j hj;rcases Finset.mem_insert.mp hj with rfl|h
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (b j h)
 obtain ⟨δ,dp,bd⟩:=low F
 refine ⟨A,B,F,δ,dp,?_,?_,?_⟩
 · intro y;obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (cover (mem_univ y));exact ⟨i,hi,hy⟩
 · intro i hi y hy b hr z
   have loc:z∈(B i).O:=stay i _ ((B i).cast_foot y hy) (Real.exp (-b)) ⟨(Real.exp_pos _).le,hr.le.trans (bd i hi)⟩
   obtain ⟨p,q,real⟩:=the_positive_ordinary_terminal_clock_has_its_exact_source_point_at_the_fixed_square_root_ratio_in_every_actual_gaussian_arm J κ kp i y ((B i).chart hy) b
   obtain ⟨reg,out,_,_⟩:=(A i).raw z ((B i).domain loc) p q
   refine ⟨loc,real,?_⟩
   intro s hs t
   exact ((B i).physical s hs z loc p q).trans (sameTranslates Qe s t (X i) z reg.1 out).symm
 · intro I j k
   choose L nn price using fun i:↥c.val=>word i I j k
   refine ⟨∑i∈F,L i,Finset.sum_nonneg (fun i _=>nn i),?_⟩
   intro i hi s hs y ky r hr m u z
   have h:=price i s hs y ky r ⟨hr.1,hr.2.trans (bd i hi)⟩
   have le:L i≤∑i∈F,L i:=Finset.single_le_sum (fun j _=>nn j) hi
   exact ⟨fun p=>(h.1 p).trans (mul_le_mul_of_nonneg_right le (sq_nonneg r)),fun p=>(h.2 p).trans (mul_le_mul_of_nonneg_right le hr.1)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_complete_actual_ordinary_positive_gravity_end_pays_uniform_sharp_metric_prices_on_its_genuine_zero_time_slice_and_every_stationary_translate_at_its_correct_material_normal_ratio
