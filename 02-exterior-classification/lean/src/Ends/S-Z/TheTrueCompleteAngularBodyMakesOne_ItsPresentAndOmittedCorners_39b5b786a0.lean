import C30RSeatEndsTheChosenPositiveWedgeOfOneFinalCountedMixedMaterialChartPaysItsFullTwoFieldSharpRindlerPriceAndAllOriginalTimeLevelCurvaturesR2
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.ChartCovariance Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

def OriginalChargedRindlerPatchAt (H:ClassificationInput (M:=M) (S:=S))(G:Ω×C→M)(κ:ℝ)(y:C):Prop:=
 ∃θ:OpenPartialHomeomorph C Ω,y∈θ.source ∧ ∃X:E→M,OriginalCountedRindlerRoom H G X θ.symm κ (c30rTod5LiftArmScreen (θ y))

structure OriginalCountedPhysicalRindlerPatch (H:ClassificationInput (M:=M) (S:=S))(G:Ω×C→M)(κ:ℝ)(i:C) where
 θ:OpenPartialHomeomorph C Ω
 near:Set C
 O:Opens E
 X:E→M
 g:Cov2
 f:Cov2
 ζ :ℝ
 C₀ :ℝ
 U:Set E
 open_near:IsOpen near
 center:i∈near
 use:near⊆θ.source
 compact_foot:IsCompact U
 in_chart:U⊆O
 origin:∀z∈U,z 0=0∧z 1=0
 foot:∀y∈near,c30rTod5LiftArmScreen (θ y)∈U
 positive:0<ζ
 upper:0<C₀
 smooth:∀a b,ContDiffOn ℝ ∞ (fun z=>g z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>f z a b) O
 det:∀z∈O,(g z).det<0
 positive_room:∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧ X z∈H.outside ∧ X z=G ((z 0,z 1),θ.symm (z 2,z 3)) ∧
    g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ f z=restMassActualNativeSpacetimeTensorPull X H.F z
 true_block:let x:=c30rTod5LiftArmScreen (θ i)
   (∀u v:E,chartB g x u v=(u 0*v 1+u 1*v 0)/2+chartB g x (c30rTod5LiftArmScreen (u 2,u 3)) (c30rTod5LiftArmScreen (v 2,v 3))) ∧
    ∀v:Ω,v≠0→0<chartB g x (c30rTod5LiftArmScreen v) (c30rTod5LiftArmScreen v)
 inside:∀y∈U,∀r∈Icc (0:ℝ) ζ,y+r • (eAxis 0+eAxis 1)∈O
 order:originalChargedAllOrderDiagonalPrices κ g U ζ ∧ originalChargedAllOrderDiagonalPrices κ f U ζ
 curvature:∀z∈O,0<z 0→0<z 1→∀s:ℝ,let B:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g
    originalDiagonalInverseSquare B z<0 ∧ |originalDiagonalMeanCurvature B z|<C₀

private theorem localClosedRindler (H:ClassificationInput (M:=M) (S:=S))(G:Ω×C→M)(κ:ℝ)(i:C)
 (ready:OriginalChargedRindlerPatchAt H G κ i):Nonempty (OriginalCountedPhysicalRindlerPatch H G κ i):=by
 classical
 obtain ⟨θ,θi,X,O,g,f,oi,sm,det,physical,frame,screen,order,C₀,cp,cur⟩:=ready
 let S':Ω→E:=c30rTod5LiftArmScreen
 have Sc:Continuous S':=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 have no:IsOpen (S' ⁻¹' (O:Set E)):=O.isOpen.preimage Sc
 obtain ⟨ε,ep,band⟩:=Metric.mem_nhds_iff.mp (no.mem_nhds (show θ i∈S' ⁻¹' (O:Set E) from oi))
 let r:=ε/2
 have rp:0<r:=half_pos ep
 let W:=Metric.closedBall (θ i) r
 let U:=S' '' W
 have k:IsCompact U:=(isCompact_closedBall (θ i) r).image Sc
 have inc:U⊆O:=by
  rintro _ ⟨v,hv,rfl⟩;exact band ((Metric.closedBall_subset_ball (half_lt_self ep)) hv)
 have axes:∀z∈U,z 0=0∧z 1=0:=by
  rintro z ⟨v,hv,rfl⟩;simp [S',c30rTod5LiftArmScreen,eAxis]
 let V:=θ.source∩θ ⁻¹' Metric.ball (θ i) r
 have vo:IsOpen V:=θ.continuousOn.isOpen_inter_preimage θ.open_source isOpen_ball
 have ip:i∈V:=⟨θi,Metric.mem_ball_self rp⟩
 obtain ⟨δ,dp,inside,rg,rf⟩:=order U k inc axes
 exact ⟨⟨θ,V,O,X,g,f,δ,C₀,U,vo,ip,inter_subset_left,k,inc,axes,
    fun y hy=>⟨θ y,Metric.ball_subset_closedBall hy.2,rfl⟩,dp,cp,sm,det,physical,⟨frame,screen⟩,inside,⟨rg,rf⟩,cur⟩⟩

def OriginalFiniteTrueAllTimeRindlerAtlas (H:ClassificationInput (M:=M) (S:=S))(G:Ω×C→M)(κ:ℝ):Prop:=
 ∃A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i,∃N:Finset C,∃δ>0,∃C₀>0,
 (∀y,∃i∈N,y∈(A i).near) ∧ (∀i∈N,δ≤(A i).ζ ∧ (A i).C₀≤C₀) ∧
 (∀i∈N,∀y∈(A i).near,∀r∈Ioo (0:ℝ) δ,
   let z:=c30rTod5LiftArmScreen ((A i).θ y)+r • (eAxis 0+eAxis 1)
   let X:=(A i).X
   z∈(A i).O ∧ X z=G ((r,r),y) ∧ ∀s:ℝ,
     let B:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g
     let F:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.F
     B z=(A i).g z ∧ F z=(A i).f z ∧ originalDiagonalInverseSquare B z<0 ∧ |originalDiagonalMeanCurvature B z|<C₀) ∧
 ∀em:Bool,∀I:List Ix4,∀j k:Ix4,∃B≥0,∀i∈N,∀y∈(A i).U,∀r∈Icc (0:ℝ) δ,
   let m:ℝ:=((actualFaceBoostExponent j+actualFaceBoostExponent k:ℤ):ℝ)
   let h:=if em then (A i).f else (A i).g
   let u:=originalMixedPhysicalCoframeWord κ m I (fun z=>h z j k)
   let z:=y+r • (eAxis 0+eAxis 1)
   (actualGraphFaceMetricSign j*actualGraphFaceMetricSign k=1→|u z-u y|≤B*r^2) ∧
   (actualGraphFaceMetricSign j*actualGraphFaceMetricSign k≠1→|u z|≤B*r)

theorem one_original_compact_angle_with_these_actual_material_room_writers_has_a_finite_unified_width_both_fields_at_all_orders_and_uniform_all_time_mean_curvatures
 [CompactSpace C](H:ClassificationInput (M:=M) (S:=S))(G:Ω×C→M)(κ:ℝ)
 (localProof:∀i:C,OriginalChargedRindlerPatchAt H G κ i):OriginalFiniteTrueAllTimeRindlerAtlas H G κ:=by
 classical
 let A (i:C):OriginalCountedPhysicalRindlerPatch H G κ i:=Classical.choice (localClosedRindler H G κ i (localProof i))
 obtain ⟨N,cov⟩:=isCompact_univ.elim_finite_subcover (fun i:C=>(A i).near) (fun i=>(A i).open_near)
  (fun y _=>mem_iUnion.mpr ⟨y,(A y).center⟩)
 have lo(L:Finset C):∃d>0,∀i∈L,d≤(A i).ζ:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i L hi ih=>
    obtain ⟨d,dp,price⟩:=ih;refine ⟨min d (A i).ζ,lt_min dp (A i).positive,?_⟩
    intro j hj;rcases Finset.mem_insert.mp hj with rfl|h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (price j h)
 obtain ⟨δ,dp,small⟩:=lo N
 let b:=1+∑i∈N,(A i).C₀
 have sum:0≤∑i∈N,(A i).C₀:=Finset.sum_nonneg (fun i _=>(A i).upper.le)
 have bound(i:C)(h:i∈N):(A i).C₀≤b:=(Finset.single_le_sum (fun j _=>(A j).upper.le) h).trans (le_add_of_nonneg_left zero_le_one)
 refine ⟨A,N,δ,dp,b,by dsimp [b];linarith,?_,fun i h=>⟨small i h,bound i h⟩,?_,?_⟩
 · intro y;obtain ⟨i,h⟩:=mem_iUnion.mp (cov (mem_univ y));obtain ⟨hi,hv⟩:=mem_iUnion.mp h;exact ⟨i,hi,hv⟩
 · intro i hi y hy r hr z X
   have zo:z∈(A i).O:=(A i).inside _ ((A i).foot y hy) r ⟨hr.1.le,hr.2.le.trans (small i hi)⟩
   have axis:z 0=r ∧ z 1=r ∧ (z 2,z 3)=(A i).θ y:=by
    dsimp only [z];simp [c30rTod5LiftArmScreen,eAxis]
   have live:0<z 0 ∧ 0<z 1:=⟨axis.1.symm ▸ hr.1,axis.2.1.symm ▸ hr.1⟩
   obtain ⟨rk,out,actual,gr,ef⟩:=(A i).positive_room z zo live.1 live.2
   refine ⟨zo,?_,?_⟩
   · rw [axis.1,axis.2.1,axis.2.2,(A i).θ.left_inv ((A i).use hy)] at actual;exact actual
   · intro s B F
     have data:=a_stationary_translate_of_every_original_material_room_reads_the_same_two_physical_fields_in_its_unchanged_coordinate_columns H X s
     have cur:=(A i).curvature z zo live.1 live.2 s
     exact ⟨(congrFun data.1 z).trans gr.symm,(congrFun data.2 z).trans ef.symm,cur.1,cur.2.trans_le (bound i hi)⟩
 · intro em I j k
   have family(i:C):originalChargedAllOrderDiagonalPrices κ (if em then (A i).f else (A i).g) (A i).U (A i).ζ:=by
    cases em <;>first | exact (A i).order.1 | exact (A i).order.2
   choose B Bp use using fun i:C=>family i I j k
   refine ⟨∑i∈N,B i,Finset.sum_nonneg (fun i _=>Bp i),?_⟩
   intro i hi y hy r hr m g u z
   have le:B i≤∑i∈N,B i:=Finset.single_le_sum (fun j _=>Bp j) hi
   obtain ⟨h1,h2⟩:=use i y hy r ⟨hr.1,hr.2.trans (small i hi)⟩
   exact ⟨fun e=>(h1 e).trans (mul_le_mul_of_nonneg_right le (sq_nonneg r)),fun e=>(h2 e).trans (mul_le_mul_of_nonneg_right le hr.1)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_original_compact_angle_with_these_actual_material_room_writers_has_a_finite_unified_width_both_fields_at_all_orders_and_uniform_all_time_mean_curvatures
