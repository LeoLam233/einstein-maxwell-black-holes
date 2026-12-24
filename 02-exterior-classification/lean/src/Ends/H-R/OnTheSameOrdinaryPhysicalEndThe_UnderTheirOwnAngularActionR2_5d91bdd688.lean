import C30RSeatEndsEveryTrueOrdinaryEndOfEitherSurfaceGravityHasTheThreeOriginalADMPotentialsOnOneSignedWholeAngularCylinderAndTheActualUniformAllOrderScaledEstimatesOnThatSamePhysicalTripleR3
import C30RSeatEndsAnAllTimePhysicalNearHorizonEstimateForAnActualOriginalPotentialForcesItsTrueSheetTraceToBeAffineTimeIndependentAndStationaryAroundTheSamePhysicalAngle
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- This predicate always refers to the old physical angular chart of the
given screen, not any replacement or spherical parametrization. -/
def ActualOriginalTripleOfHorizonTracePrices {C:Type*}[TopologicalSpace C][ChartedSpace Y C]
 (g:ℝ×(ℝ×C)→V₃):Prop:=
 ∀i:C,
 let e:=chartAt Y i;let K:=actualSingleNullCollarRead
 let L:=fun z:E=>g ((K z).1,(K z).2.1,e.symm (K z).2.2)
 ∃d>0,∃a>0,Metric.closedBall (e i) a⊆e.target ∧
 let W:=K ⁻¹' (Ioo (-d) d×ˢ((univ:Set ℝ)×ˢMetric.ball (e i) a))
 ∀ f:E→ℝ,(f=(fun z=>(L z).1) ∨ f=(fun z=>(L z).2.1) ∨ f=(fun z=>(L z).2.2))→
     ActualTrueNearHorizonWordPrice W f

theorem a_uniform_true_three_potential_trace_is_affine_time_independent_on_its_complete_old_material_screen
 {C:Type*}[TopologicalSpace C][ChartedSpace Y C](g:ℝ×(ℝ×C)→V₃)
 (price:ActualOriginalTripleOfHorizonTracePrices g):
 ∀v i,g (0,v,i)=g (0,0,i):=by
 intro v i
 let e:=chartAt Y i
 let b:=e i
 let K:=actualSingleNullCollarRead
 let L:=fun z:E=>g ((K z).1,(K z).2.1,e.symm (K z).2.2)
 obtain ⟨d,dp,a,ap,_,estimate⟩:=price i
 let W:=K ⁻¹' (Ioo (-d) d×ˢ((univ:Set ℝ)×ˢMetric.ball b a))
 let z:=fun t:ℝ=>t • eAxis 0+b.1 • eAxis 2+b.2 • eAxis 3
 have co(t:ℝ):K (z t)=(0,t,b):=by
   ext <;> simp [K,z,actualSingleNullCollarRead,axisRead,eAxis]
 have all(t:ℝ):z t∈W:=by
   change K (z t)∈Ioo (-d) d×ˢ((univ:Set ℝ)×ˢMetric.ball b a)
   rw [co];exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,Metric.mem_ball_self ap⟩
 have val(t:ℝ):L (z t)=g (0,t,i):=by
   dsimp only [L];rw [co];change g (0,t,e.symm (e i))=_;rw [e.left_inv (mem_chart_source Y i)]
 have same(f:E→ℝ)(hf:f=(fun w=>(L w).1)∨f=(fun w=>(L w).2.1)∨f=(fun w=>(L w).2.2)):
       f (z v)=f (z 0):=by
   have k:=the_uniform_all_time_near_horizon_value_price_makes_the_same_original_sheet_trace_literally_constant_along_every_generator
      f W b all (estimate f hf) v
   simpa only [z,zero_smul,zero_add] using k
 have pair:L (z v)=L (z 0):=Prod.ext (same _ (Or.inl rfl)) (Prod.ext (same _ (Or.inr (Or.inl rfl))) (same _ (Or.inr (Or.inr rfl))))
 simpa only [val] using pair

theorem the_same_three_literal_ADM_potentials_on_one_original_counted_gaussian_end_have_uniform_all_order_prices_and_a_true_stationary_angular_trace_on_their_original_complete_zero_sheet
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
 (ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
 (period:∃p>0,∀x∈c.val,F p x=x):
 letI:ChartedSpace Y ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃p>0,∃δ>0,∃g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g ∧
  (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (J r (v,y)),adm.magnetic (J r (v,y)),adm.twist (J r (v,y)))) ∧
  (∀r v y,g (r,v+p,y)=g (r,v,y)) ∧ ActualOriginalTripleOfHorizonTracePrices g ∧
  (∀v y,g (0,v,y)=g (0,0,y)) ∧ ∀s y,g (0,0,D.P.eval s y)=g (0,0,y):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 intro Q J
 obtain ⟨p,pp,δ,dp,g,gs,ag,periodic,price⟩:=the_counted_original_normalized_gaussian_end_of_either_surface_gravity_owns_one_smooth_periodic_triple_of_actual_ADM_potentials_and_uniform_all_order_scaled_estimates_on_that_very_triple adm R F c D up T κ ch u V N model period
 have tr:=a_uniform_true_three_potential_trace_is_affine_time_independent_on_its_complete_old_material_screen g price
 refine ⟨p,pp,δ,dp,g,gs,ag,periodic,price,tr,?_⟩
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,half,_⟩:=model
 obtain ⟨d,hp,j,base,move,_⟩:=half
 apply the_literal_original_stationarity_of_a_smooth_signed_true_potential_and_its_time_independent_sheet_trace_force_invariance_under_the_original_moving_angle D.P.eval g (min d δ) (lt_min hp dp) gs.continuous _ tr
 intro r hr v s y
 have hδ:r∈Ioo (0:ℝ) δ:=⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
 let rr:↥(Ioo (0:ℝ) d):=⟨r,hr.1,hr.2.trans_le (min_le_left _ _)⟩
 let z:=j rr (v,y)
 have exactMove:J r (v+s,D.P.eval s y)=H.flow.eval (orientedStationaryTime up s) z.val:=
   (base rr _).symm.trans (move rr s (v,y))
 have a:=adm.potentialsStationary z.val z.property (orientedStationaryTime up s)
 have w:=adm.twistStationary z.val z.property (orientedStationaryTime up s)
 let f:M→V₃:=fun q=>(adm.electric q,adm.magnetic q,adm.twist q)
 have x₀:z.val=J r (v,y):=base rr (v,y)
 have h:f (H.flow.eval (orientedStationaryTime up s) z.val)=f z.val:=Prod.ext a.1 (Prod.ext a.2 w)
 exact (ag r hδ (v+s) (D.P.eval s y)).trans (((congrArg f exactMove).trans (h.trans (congrArg f x₀))).trans (ag r hδ v y).symm)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_uniform_true_three_potential_trace_is_affine_time_independent_on_its_complete_old_material_screen
#print axioms EMClassification.C30RSeatEnds.the_same_three_literal_ADM_potentials_on_one_original_counted_gaussian_end_have_uniform_all_order_prices_and_a_true_stationary_angular_trace_on_their_original_complete_zero_sheet
