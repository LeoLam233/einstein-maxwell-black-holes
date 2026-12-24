import C30RTod6TheCenteredTimeAngleOfTheSameGraphInEveryActualFiniteEndZoomIsItsFullAnnularAngleOnTheOriginalUnchangedMaximalFilling
import C30RTod6TheGenuineCanonicalMaximalGraphThroughoutTheFullPositiveGravityAngularRoomPaysItsPhysicalTimeVectorAndClockAndUsesOnlyItsActualFutureNormal
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)

private theorem physicalCompactDomainIsEventuallyUncut
 (C:Set V)(kc:IsCompact C)(U:ℕ→Set V)(op:∀n,IsOpen (U n))(inc:Monotone U)
 (inside:C⊆⋃n,U n):
 ∃N,∀n≥N,C⊆U n:=by
 classical
 obtain ⟨S,cov⟩:=kc.elim_finite_subcover U op inside
 let N:=S.sup id
 refine ⟨N,?_⟩
 intro n hn x hx
 obtain ⟨m,hm,here⟩:=mem_iUnion₂.mp (cov hx)
 have mN:m≤N:=Finset.le_sup (f:=id) hm
 exact inc (mN.trans hn) here

/-- A single positive lower physical radius and a single compact subset of
the *old* normalized spatial chart contain all the recentered comparison
rectangles, not just the central points. Either the retreating original
radial wall or a genuine compact exhaustion therefore gives one filling
index beyond which every one of these tests sees the unchanged solution. -/
theorem c30rTod6_all_true_recentred_spatial_tests_on_a_buffered_normalized_finite_end_annulus_remain_inside_one_actual_positive_compact_original_domain_above_all_late_receding_fillings
 (K:Set V)(kc:IsCompact K)(pos:∀x∈K,0<x 0)(R A:ℝ)(rp:0<R)(ap:0<A):
 let Z:={y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤A ∧ |y 2|≤A}
 let S:=fun (x:V)=>c30rTod6TrueRindlerSpatialRecenter (x 0) (x 1,x 2)
 ∃(C:Set V)(m:ℝ),IsCompact C ∧ 0<m ∧ (∀q∈C,m≤q 0) ∧
 (∀x∈K,MapsTo (S x) Z C) ∧ (∀q∈C,∃x∈K,∃y∈Z,S x y=q) ∧
 (∀(ε:ℝ),0<ε→∀(wall:ℕ→ℝ),Tendsto wall atTop (𝓝 0)→∀ᶠ j in atTop,∀x∈K,∀y∈Z,wall j<ε*(S x y) 0) ∧
 ∀(U:ℕ→Set V),(∀j,IsOpen (U j))→Monotone U→C⊆⋃j,U j→∃N,∀j≥N,∀x∈K,MapsTo (S x) Z (U j):=by
 intro Z S
 obtain ⟨_,zc,_,_,_,_,coords,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A rp ap
 let F:V×V→V:=fun q=>S q.1 q.2
 have slot(i:Ix3):Continuous (fun q:V×V=>q.1 i):=(PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) i).comp continuous_fst
 have fc:Continuous F:=by
   exact (((slot 1).smul (continuous_const (y:=endUnitAxis 1))).add ((slot 2).smul (continuous_const (y:=endUnitAxis 2)))).add ((slot 0).smul continuous_snd)
 let C:=F '' (K×ˢZ)
 have compact:IsCompact C:=(kc.prod zc).image fc
 have falls(x:V)(hx:x∈K):MapsTo (S x) Z C:=by
   intro y hy;exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
 have fromOld(q:V)(hq:q∈C):∃x∈K,∃y∈Z,S x y=q:=by
   obtain ⟨⟨x,y⟩,h,e⟩:=hq
   exact ⟨x,h.1,y,h.2,e⟩
 have radial(q:V)(hq:q∈C):0<q 0:=by
   obtain ⟨x,hx,y,hy,rfl⟩:=fromOld q hq
   have yp:=((coords y).mp hy).1.1
   have yp':0<y 0:=(Real.exp_pos _).trans_le yp
   simpa [S,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis] using mul_pos (pos x hx) yp'
 obtain ⟨m,mp,lb⟩:∃m>0,∀q∈C,m≤q 0:=by
   by_cases ne:C.Nonempty
   · obtain ⟨q,hq,lo⟩:=compact.exists_isMinOn (f:=fun q:V=>q 0) ne ((PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0).continuousOn)
     exact ⟨q 0,radial q hq,fun y hy=>lo hy⟩
   · exact ⟨1,zero_lt_one,fun q hq=>(ne ⟨q,hq⟩).elim⟩
 refine ⟨C,m,compact,mp,lb,falls,fromOld,?_,?_⟩
 · intro ε ep wall van
   have h:∀ᶠ j in atTop,wall j<ε*m:=van.eventually (Iio_mem_nhds (mul_pos ep mp))
   exact h.mono (fun j hj x hx y hy=>hj.trans_le (mul_le_mul_of_nonneg_left (lb _ (falls x hx hy)) ep.le))
 · intro U op mon covered
   obtain ⟨N,later⟩:=physicalCompactDomainIsEventuallyUncut C compact U op mon covered
   exact ⟨N,fun j hj x hx y hy=>later j hj (falls x hx hy)⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_all_true_recentred_spatial_tests_on_a_buffered_normalized_finite_end_annulus_remain_inside_one_actual_positive_compact_original_domain_above_all_late_receding_fillings
