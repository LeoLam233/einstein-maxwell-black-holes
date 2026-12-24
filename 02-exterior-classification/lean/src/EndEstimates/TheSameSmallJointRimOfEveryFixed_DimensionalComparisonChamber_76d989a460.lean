import C30RTod6AtEachTruePositiveFixedSphereTheArbitraryOriginalUnitNormalLapseDependsOnlyOnTheGermOfTheUniqueNativeRootAndEverySuchGermIsOnTheLateUncutPage
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "Π₀"=>(ℝ×Ω)

/-- A physical normal lives at a genuine event in the punctured unit chamber, not just on the angular page. Choose the centre and radius before the late cuts. -/
theorem c30rTod6_the_same_fixed_comparison_sphere_on_all_late_physical_cuts_lies_simultaneously_in_its_normalized_punctured_ball_and_in_its_own_true_open_page
 {Y:Type*}[TopologicalSpace Y](k:OpenPartialHomeomorph Y Ω)(y:Ω)(hy:y∈k.target)(v lo ε b width:ℝ)(ep:0<ε)(bp:0<b)(wp:0<width):
 ∃c d:ℝ,0<c ∧ c≤b ∧ 0<d ∧ d≤width ∧
 ∀cuts s:ℕ→ℝ,Tendsto cuts atTop atTop→∀ρ∈Ioc (0:ℝ) d,∀ᶠ n in atTop,∀x:V,
 (s n,(y.1+ε*x 1,y.2+ε*x 2))∈closedBall (v,y) c→ε*x 0=ρ→
 x∈ball (0:V) 1∩{x|0<x 0} ∧ x∈c30rTod6EntireOriginalMovingAnnulus k y ε (cuts n) lo:=by
 obtain ⟨c₀,d₀,cp,cb,dp,dw,inside⟩:=c30rTod6_one_smaller_original_angular_and_depth_neighbourhood_keeps_the_germs_of_every_fixed_positive_sphere_on_the_same_original_page_of_all_late_fillings k y hy v lo b width bp wp
 let C:=fun p:Π₀=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 have cc:Continuous C:=(c30rTod6TrueNormalizedPositiveMeridianLinear ε).continuous.comp (continuous_id.sub continuous_const)
 have zero:C (0,y)=0:=by simp [C]
 have mapped:Tendsto C (𝓝 ((0,y):Π₀)) (𝓝 (0:V)):=zero ▸ cc.continuousAt
 obtain ⟨t,tp,tube⟩:=Metric.mem_nhds_iff.mp (mapped.eventually (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : 0<(1:ℝ)))))
 let c:=min c₀ (t/2)
 let d:=min d₀ (t/2)
 refine ⟨c,d,lt_min cp (half_pos tp),(min_le_left _ _).trans cb,lt_min dp (half_pos tp),(min_le_left _ _).trans dw,?_⟩
 intro cuts s grows ρ hρ
 have hd:ρ∈Ioc (0:ℝ) d₀:=⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
 filter_upwards [inside ε cuts s grows ρ hd] with n page
 intro x hit level
 let a:Ω:=(y.1+ε*x 1,y.2+ε*x 2)
 have hdang:max (dist (s n) v) (dist a y)≤c:=mem_closedBall.mp hit
 have ha:dist a y<t:=(le_max_right _ _).trans_lt (hdang.trans_lt ((min_le_right _ _).trans_lt (half_lt_self tp)))
 have hr:dist ρ 0<t:=by rw [Real.dist_eq,sub_zero,abs_of_pos hρ.1];exact hρ.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self tp))
 have hitTop:(ρ,a)∈ball ((0,y):Π₀) t:=show max (dist ρ 0) (dist a y)<t from max_lt hr ha
 have back:C (ρ,a)=x:=by
   rw [←level]
   apply PiLp.ext;intro i;fin_cases i <;>
    simp [a,C,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
 have xb:C (ρ,a)∈ball (0:V) 1:=tube hitTop
 have xpos:0<x 0:=by by_contra! bad;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ep.le bad)) (level ▸ hρ.1)
 exact ⟨⟨back ▸ xb,xpos⟩,page x ((closedBall_subset_closedBall (min_le_left _ _)) hit) level⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_fixed_comparison_sphere_on_all_late_physical_cuts_lies_simultaneously_in_its_normalized_punctured_ball_and_in_its_own_true_open_page
