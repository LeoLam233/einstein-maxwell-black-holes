import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3
import C30RSeatEndsTheEntireOrdinaryPositiveGravityHorizonCarriesTheSharpDeformationAtItsActualClockZeroRatioAndAllTrueTimeTranslatesOnOneFiniteOriginalAngularAtlasR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Metric Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

theorem all_actual_compactly_labelled_positive_normal_clock_rooms_have_one_finite_source_cover_and_one_absolute_inverse_time_margin_on_every_small_radius_and_every_sharp_parameter
 {C:Type*}[TopologicalSpace C][CompactSpace C]
 (θ:∀i:C,OpenPartialHomeomorph C Ω)(self:∀i,i∈(θ i).source)
 (g:C→ℝ→Cov2)(O:C→Set E)(Oopen:∀i,IsOpen (O i))
 (x:∀i:C,E)(r0:∀i,x i=c30rTod5LiftArmScreen (θ i i))(xi:∀i,x i∈O i)
 (dir:E)(a:Ix4→ℝ)
 (localPrice:∀i,∃c>0,∃V:Set E,IsOpen V∧x i∈V∧∀s∈Icc (0:ℝ) 1,∀z∈V,
   (g i s z).det<0∧c30rTod5ActualClockDualSquare (g i s z) a≤ -c):
 ∃(N:Finset C)(V:C→Set C)(d m:ℝ),0<d∧0<m∧(∀i,IsOpen (V i)∧i∈V i∧V i⊆(θ i).source)∧
 (∀y,∃i∈N,y∈V i)∧∀i∈N,∀y∈V i,∀r∈Ico (0:ℝ) d,
    let z:=c30rTod5LiftArmScreen (θ i y)+r • dir
    z∈O i ∧ ∀s∈Icc (0:ℝ) 1,(g i s z).det<0 ∧ c30rTod5ActualClockDualSquare (g i s z) a≤-m:=by
 classical
 choose c cp U uo ui bound using localPrice
 let L:=c30rTod5LiftArmScreen
 have lc:Continuous L:=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 let f (i:C):ℝ×C→E:=fun w=>L (θ i w.2)+w.1 • dir
 have fc(i:C):ContinuousAt (f i) (0,i):=by
   have g:ContinuousAt (fun w:ℝ×C=>θ i w.2) (0,i):=ContinuousAt.comp (f:=fun z:ℝ×C=>z.2) (g:=fun y:C=>θ i y) (x:=((0:ℝ),i)) ((θ i).continuousAt (self i)) continuousAt_snd
   exact (lc.continuousAt.comp g).add (continuousAt_fst.smul continuousAt_const)
 have fw(i:C):f i (0,i)=x i:=by simp [f,r0 i,L]
 have localRoom(i:C):∃V':Set C,IsOpen V'∧i∈V'∧V'⊆(θ i).source∧∃d>0,∀y∈V',∀r∈Ico (0:ℝ) d,
     f i (r,y)∈O i∩U i:=by
   have ne:(f i) ⁻¹' (O i∩U i)∈𝓝 (0:ℝ)×ˢ𝓝 i:=by
     rw [←nhds_prod_eq]
     apply (fc i).tendsto
     exact ((Oopen i).inter (uo i)).mem_nhds (by rw [fw]; exact ⟨xi i,ui i⟩)
   obtain ⟨R,hR,A,hA,sub⟩:=Filter.mem_prod_iff.mp ne
   obtain ⟨d,dp,small⟩:=Metric.mem_nhds_iff.mp hR
   obtain ⟨A',aa,oa,ia⟩:=_root_.mem_nhds_iff.mp hA
   refine ⟨A'∩(θ i).source,oa.inter (θ i).open_source,⟨ia,self i⟩,inter_subset_right,d,dp,?_⟩
   intro y hy r hr
   have near:r∈Metric.ball (0:ℝ) d:=by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hr.1] using hr.2
   exact sub ⟨small near,aa hy.1⟩
 choose V vo vi dom w wp stay using localRoom
 obtain ⟨N,cov⟩:=isCompact_univ.elim_finite_subcover V vo (fun y _=>mem_iUnion.mpr ⟨y,vi y⟩)
 have low (L:Finset C):∃d>0,∀i∈L,d≤min (w i) (c i):=by
   induction L using Finset.induction_on with
   | empty=>exact ⟨1,by norm_num,by simp⟩
   | @insert i I ni ih=>
     obtain ⟨d,dp,lo⟩:=ih
     refine ⟨min (min (w i) (c i)) d,lt_min (lt_min (wp i) (cp i)) dp,?_⟩
     intro j hj;rcases Finset.mem_insert.mp hj with rfl|hj
     · exact min_le_left _ _
     · exact (min_le_right _ _).trans (lo j hj)
 obtain ⟨d,dp,small⟩:=low N
 refine ⟨N,V,d,d,dp,dp,fun i=>⟨vo i,vi i,dom i⟩,?_,?_⟩
 · intro y;obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (cov (mem_univ y));exact ⟨i,hi,hy⟩
 · intro i hi y hy r hr z
   have st:=stay i y hy r ⟨hr.1,hr.2.trans_le ((small i hi).trans (min_le_left _ _))⟩
   refine ⟨st.1,?_⟩
   intro s hs
   have P:=bound i s hs z st.2
   exact ⟨P.1,P.2.trans (neg_le_neg ((small i hi).trans (min_le_right _ _)))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_actual_compactly_labelled_positive_normal_clock_rooms_have_one_finite_source_cover_and_one_absolute_inverse_time_margin_on_every_small_radius_and_every_sharp_parameter
