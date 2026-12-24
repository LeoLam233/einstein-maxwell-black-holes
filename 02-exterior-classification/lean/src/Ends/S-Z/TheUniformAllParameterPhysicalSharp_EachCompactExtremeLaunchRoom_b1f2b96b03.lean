import C30RSeatEndsTheActuallyMeasuredStaticTimeExtremeModelHasItsOwnNegativeDeterminantAndExactInverseClockColumnInTheNativeFourAxesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod4
open scoped BigOperators Topology Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- A compact region of launch angles at unit radial ratio, with the full
closed Ernst parameter interval. The remainder is on the physical
four-dimensional pullback, uniformly in material time and parameter. -/
theorem the_uniform_physical_Ernst_family_on_the_unit_radius_launch_of_a_compact_angular_room_has_one_common_negative_inverse_clock_margin
 {C:Type*}[TopologicalSpace C](K:Set C)(kc:IsCompact K)
 (F:ℝ→C→Matrix Ix4 Ix4 ℝ)(G:ℝ→ℝ→C→Matrix Ix4 Ix4 ℝ)
 (cont:∀s∈Icc (0:ℝ) 1,∀y∈K,ContinuousAt (fun z:ℝ×C=>F z.1 z.2) (s,y))
 (valid:∀s∈Icc (0:ℝ) 1,∀y∈K,(F s y).det<0 ∧ c30rTod5ActualClockDualSquare (F s y) stationTime<0)
 (δ:ℝ)(dp:0<δ)
 (rate:∀i j:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀y∈K,|G ε s y i j-F s y i j|≤B*ε):
 ∃η>0,∃m>0,η≤δ ∧ ∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀y∈K,
 (G ε s y).det<0 ∧ c30rTod5ActualClockDualSquare (G ε s y) stationTime≤ -m:=by
 classical
 let P:=(Icc (0:ℝ) 1) ×ˢ K
 let f:ℝ×C→C30RTod5ActualClockPair:=fun z=>(F z.1 z.2,stationTime)
 have c:ContinuousOn f P:=by
   intro z hz;exact ((cont z.1 hz.1 z.2 hz.2).prodMk continuousAt_const).continuousWithinAt
 obtain ⟨m,mp,θ,tp,safe⟩:=c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin P (isCompact_Icc.prod kc) f c (fun z h=>valid z.1 h.1 z.2 h.2)
 choose B B0 bd using rate
 let D:=1+∑i:Ix4,∑j:Ix4,B i j
 have pp:0<D:=add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>B0 i j)))
 have each(i j:Ix4):B i j≤D:=by
   have a:B i j≤∑k:Ix4,B i k:=Finset.single_le_sum (fun k _=>B0 i k) (Finset.mem_univ j)
   have b:(∑k:Ix4,B i k)≤∑l:Ix4,∑k:Ix4,B l k:=Finset.single_le_sum (fun l _=>Finset.sum_nonneg (fun k _=>B0 l k)) (Finset.mem_univ i)
   exact (a.trans b).trans (le_add_of_nonneg_left zero_le_one)
 refine ⟨min δ (θ/D),lt_min dp (div_pos tp pp),m,mp,min_le_left _ _,?_⟩
 intro ε er s hs y hy
 have old:ε∈Ioo (0:ℝ) δ:=⟨er.1,er.2.trans_le (min_le_left _ _)⟩
 have pd:D*ε<θ:=by rw [mul_comm];exact (lt_div_iff₀ pp).mp (er.2.trans_le (min_le_right _ _))
 have near:‖G ε s y-F s y‖≤D*ε:=by
   rw [Matrix.norm_le_iff (mul_nonneg pp.le er.1.le)]
   intro i j;exact (Real.norm_eq_abs _).trans_le ((bd i j ε old s hs y hy).trans (mul_le_mul_of_nonneg_right (each i j) er.1.le))
 apply safe (s,y) ⟨hs,hy⟩ (G ε s y,stationTime)
 rw [dist_eq_norm,Prod.norm_def]
 change max ‖G ε s y-F s y‖ ‖stationTime-stationTime‖<θ
 rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
 exact near.trans_lt pd
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_uniform_physical_Ernst_family_on_the_unit_radius_launch_of_a_compact_angular_room_has_one_common_negative_inverse_clock_margin
