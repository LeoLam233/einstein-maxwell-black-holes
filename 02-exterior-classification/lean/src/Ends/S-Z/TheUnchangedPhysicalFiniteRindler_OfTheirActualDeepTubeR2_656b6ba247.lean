import C30RSeatEndsTheActualOrVirtualAngularZeroSectionOfEveryPositiveReturnRindlerPatchIsTotallyGeodesicForItsOwnSignedMetricAndItsTrueExteriorTimeDirectionIsStrictlyTimelikeR3
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

variable {C':Type*}[TopologicalSpace C']
def OriginalActualRindlerZeroSectionsAndUniformTimeLegOnTheSameTube
 (H:ClassificationInput (M:=M) (S:=S))(G:Y×C'→M)(κ:ℝ):Prop:=
 ∃ A:∀i:C',OriginalCountedPhysicalRindlerPatch H G κ i,
 (∀i:C',let g:=(A i).g;let x:=c30rTod5LiftArmScreen ((A i).θ i)
    ∀a b:Ix4,(a=2∨a=3)→(b=2∨b=3)→christoffel g x 0 a b=0 ∧ christoffel g x 1 a b=0) ∧
 ∃N:Finset C',∃V:C'→Set C',∃w>0,(∀y,∃i∈N,y∈V i) ∧
 (∀i∈N,IsOpen (V i) ∧ V i⊆(A i).near) ∧
 ∀i∈N,∀y∈V i,∀r∈Ioo (0:ℝ) w,∀s:ℝ,
  let z:=c30rTod5LiftArmScreen ((A i).θ y)+r • (eAxis 0+eAxis 1)
  let X:=(A i).X
  let K:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g
  X z=G ((r,r),y) ∧ chartB K z (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)< -(1/2:ℝ) ∧ originalDiagonalInverseSquare K z<0

theorem the_same_compact_rindler_tube_including_its_actual_omitted_axis_limits_has_totally_geodesic_angular_zero_sections_and_one_true_uniform_timelike_time_leg_together_with_its_spacelike_time_levels
 [CompactSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:Y×C'→M)(κ T a d:ℝ)(ag:1<a)(dp:0<d)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y))
 (atlas:OriginalFiniteTrueAllTimeRindlerAtlas H G κ):OriginalActualRindlerZeroSectionsAndUniformTimeLegOnTheSameTube H G κ:=by
 classical
 obtain ⟨A,_⟩:=atlas
 let S:Y→E:=c30rTod5LiftArmScreen
 have sc:Continuous S:=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 let ft:=fun (i:C')(r:ℝ)(y:C')=>S ((A i).θ y)+r • (eAxis 0+eAxis 1)
 have origin(i:C'):ft i 0 i=S ((A i).θ i):=by simp [ft]
 have pos(i:C')(r:ℝ)(y:C'):ft i r y 0=r ∧ ft i r y 1=r ∧ (ft i r y 2,ft i r y 3)=(A i).θ y:=by
   dsimp only [ft,S];simp [c30rTod5LiftArmScreen,eAxis]
 have paid(i:C'):=the_actual_counted_rindler_patch_derives_the_vanishing_of_both_true_normal_second_fundamental_coefficients_and_the_timelike_physical_time_leg_at_all_stationary_translates H G κ T a d ag dp i (A i) ret
 refine ⟨A,fun i=>(paid i).1,?_⟩
 have localRoom(i:C'):∃(V:Set C')(δ:ℝ),IsOpen V ∧ i∈V ∧ V⊆(A i).near ∧ 0<δ ∧
   ∀y∈V,∀r∈Ioo (0:ℝ) δ,∀s:ℝ,
     let z:=ft i r y;let X:=(A i).X;let K:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g
     X z=G ((r,r),y) ∧ chartB K z (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)< -(1/2:ℝ) ∧ originalDiagonalInverseSquare K z<0:=by
  have ctr:= (A i).center
  have θc : ContinuousAt (A i).θ i:=(A i).θ.continuousOn.continuousAt ((A i).θ.open_source.mem_nhds ((A i).use ctr))
  have fc:ContinuousAt (fun z:ℝ×C'=>ft i z.1 z.2) (0,i):=
    (sc.continuousAt.comp (θc.comp continuous_snd.continuousAt)).add (continuous_fst.continuousAt.smul continuousAt_const)
  have nb:∀ᶠ z:ℝ×C' in 𝓝 (0,i),ft i z.1 z.2∈(A i).O ∧
     (0<ft i z.1 z.2 0→0<ft i z.1 z.2 1→∀s,let K:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘(A i).X) H.g
       chartB K (ft i z.1 z.2) (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)< -(1/2:ℝ)):=by
    have no : ∀ᶠ z:E in 𝓝 (S ((A i).θ i)), z∈(A i).O := (A i).O.isOpen.mem_nhds ((A i).in_chart ((A i).foot i ctr))
    have n:=no.and (paid i).2
    exact fc.eventually (by simpa only [origin] using n)
  obtain ⟨L,nL,V,nV,inside⟩:=mem_nhds_prod_iff.mp nb
  obtain ⟨w,wp,small⟩:=Metric.mem_nhds_iff.mp nL
  obtain ⟨W,wv,wo,wi⟩:=mem_nhds_iff.mp nV
  refine ⟨W∩(A i).near,w,wo.inter (A i).open_near,⟨wi,ctr⟩,inter_subset_right,wp,?_⟩
  intro y hy r hr s z X K
  have rL:r∈L:=small (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2)
  have nb:=@inside (r,y) ⟨rL,wv hy.1⟩
  obtain ⟨ra,rb,θy⟩:=pos i r y
  have ap:0<z 0:=ra.symm ▸ hr.1
  have bp:0<z 1:=rb.symm ▸ hr.1
  have read:=((A i).positive_room z nb.1 ap bp).2.2.1
  rw [ra,rb,θy,(A i).θ.left_inv ((A i).use hy.2)] at read
  exact ⟨read,nb.2 ap bp s,((A i).curvature z nb.1 ap bp s).1⟩
 choose V d vo vi sub dp pay using localRoom
 obtain ⟨N,cover⟩:=isCompact_univ.elim_finite_subcover V vo (fun x _=>mem_iUnion.mpr ⟨x,vi x⟩)
 have lo(L:Finset C'):∃v>0,∀i∈L,v≤d i:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i L _ ih=>
   obtain ⟨v,vp,below⟩:=ih
   refine ⟨min v (d i),lt_min vp (dp i),?_⟩
   intro x hx;rcases Finset.mem_insert.mp hx with rfl|hl
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (below x hl)
 obtain ⟨δ,δp,below⟩:=lo N
 refine ⟨N,V,δ,δp,?_,fun i _=>⟨vo i,sub i⟩,?_⟩
 · intro y;obtain ⟨i,h⟩:=mem_iUnion.mp (cover (mem_univ y));obtain ⟨hi,hv⟩:=mem_iUnion.mp h;exact ⟨i,hi,hv⟩
 · intro i hi y hy r hr
   exact pay i y hy r ⟨hr.1,hr.2.trans_le (below i hi)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_compact_rindler_tube_including_its_actual_omitted_axis_limits_has_totally_geodesic_angular_zero_sections_and_one_true_uniform_timelike_time_leg_together_with_its_spacelike_time_levels
