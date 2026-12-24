import C30RTod5TheUnchangedPhysicalExtremeMaximalRoofsOwnTheSameLocalFirstHolderJetDirectlyFromTheirActualWeakEquationAndPressure
import C30RTod5TheSameSmallFixedAlphaRoofOwnsUniformlyVanishingThreeNativeSlopesOnItsTrueInteriorFromTheActualFirstHolderPriceR2
import C30RTod5TheSameActualSpacetimeComponentTwoJetsControlBothWholeMatrixDerivativeOperatorsForItsRealNonstationaryHeightSourceR3

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap Metric TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- A real fixed-alpha extreme roof fixed by the original old maximal
equation has its three native first slopes tending uniformly to zero
with the physical scale. The second ambient derivative is enough:
the graph estimate is its own nonstationary first Hölder estimate,
and no second graph derivative is assumed. -/
theorem c30rTod5_the_same_genuine_old_extreme_roof_weak_equation_and_small_height_force_vanishing_of_all_three_own_first_columns_on_a_fixed_true_inner_ball
    (G:ℝ→Cov2)(h:ℝ→V→ℝ)(W K:Set E)(Wo:IsOpen W)(KW:K⊆W)(Kv:Convex ℝ K)
    (x:V)(d η R m B B₁ a:ℝ)(dp:0<d)(ηp:0<η)(R0:0≤R)(mp:0<m)(B0:0≤B)(B₁0:0≤B₁)(ap:0<a)
    (gS:∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) W)
    (gP:∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K,
      ‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤B)
    (gV:∀ε∈Ioo (0:ℝ) η,∀z∈K,‖(G ε z)⁻¹‖≤B₁∧(G ε z).det≤ -a∧
      (G ε z).transpose=G ε z ∧ G ε z 0 0<0 ∧
      ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G ε z) v w=graphMinkowskiPair (L v) (L w))
    (hs:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (h ε) (ball x d))
    (graph:∀ε∈Ioo (0:ℝ) η,∀y∈ball x d,
      let q:=actualGraphFullJetDisplay (h ε) y
      actualGraphNativeFullJetEvent q∈K ∧
      ‖fderiv ℝ (h ε) y‖≤R ∧ ‖q.2.2‖≤R ∧ m≤actualGraphNativeFullJetPressure (G ε) q)
    (weak:∀ε∈Ioo (0:ℝ) η,∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball x d→
      (∫y,stationaryGraphWeakIntegrand
        (fun z i=>actualGraphVerticalFrozenJetFlux (G ε) i.succ (actualGraphFullJetDisplay (h ε) z))
        (actualGraphVerticalOriginalLowerSource (G ε)∘actualGraphFullJetDisplay (h ε)) φ y)=0)
    (small:∀c>0,∃s>0,∀ε∈Ioo (0:ℝ) s,∀y∈ball x d,|h ε y|≤c):
    ∃r>0,∀b>0,∃ε₀>0,ε₀≤η ∧ ∀ε∈Ioo (0:ℝ) ε₀,∀y∈ball x r,∀i:Ix3,
      |fderiv ℝ (h ε) y (endUnitAxis i)|≤b:=by
  let I:=Ioo (0:ℝ) η
  let C:=B+B₁+B*‖eAxis 0‖
  have C0:0≤C:=by dsimp only [C];positivity
  have Bc:B≤C:=by dsimp only [C];nlinarith only [B₁0,mul_nonneg B0 (norm_nonneg (eAxis 0))]
  have B₁c:B₁≤C:=by dsimp only [C];nlinarith only [B0,mul_nonneg B0 (norm_nonneg (eAxis 0))]
  have Btc:B*‖eAxis 0‖≤C:=by dsimp only [C];linarith only [B0,B₁0]
  have mat(ε:I):=c30rTod5_a_true_componentwise_two_jet_price_controls_its_physical_whole_metric_and_the_differentiated_time_row_operator
    (G ε) W K Wo KW B B0 (gS ε ε.property) (gP ε ε.property)
  obtain ⟨r,rp,α,D,αp,_,D0,hold⟩:=
    c30rTod5_the_real_old_extreme_roof_family_owns_a_uniform_first_holder_jet_from_its_true_indexed_physical_maximal_equations
      (fun ε:I=>G ε) (fun ε:I=>h ε) W K Wo KW Kv x d R m C a dp R0 mp C0 ap
      (fun ε=>(mat ε).1)
      (fun ε z zk=>by
        obtain ⟨G₀,G₁,Gt,Gt₁⟩:=(mat ε).2 z zk
        have v:=gV ε ε.property z zk
        exact ⟨G₀.trans Bc,v.1.trans B₁c,v.2.1,G₁.trans Bc,Gt.trans Btc,Gt₁.trans Btc⟩)
      (fun ε z zk=>(gV ε ε.property z zk).2.2)
      (fun ε=>(hs ε ε.property).of_le (by simp)) (fun ε y hy=>(graph ε ε.property y hy).2.1)
      (fun ε y hy=>⟨(graph ε ε.property y hy).1,(graph ε ε.property y hy).2.2.1,(graph ε ε.property y hy).2.2.2⟩)
      (fun ε=>weak ε ε.property)
  let δ:=min (r/2) (d/2)
  have δp:0<δ:=lt_min (half_pos rp) (half_pos dp)
  have dx:closedBall x δ⊆ball x d:=closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self dp))
  have rx:closedBall x δ⊆ball x r:=closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self rp))
  have v:=c30rTod5_the_same_small_extreme_height_and_its_own_true_uniform_holder_slopes_make_all_its_native_first_columns_vanish_uniformly
    h x (ball x d) isOpen_ball δ η D α δp ηp D0 αp dx hs
    (fun c cp=>by
      obtain ⟨s,sp,f⟩:=small c cp
      exact ⟨s,sp,fun ε eε y hy=>f ε eε y (dx hy)⟩)
    (fun ε eε y hy z hz i=>(hold (⟨ε,eε⟩:I) i).2 y (rx hy) z (rx hz))
  refine ⟨δ/2,half_pos δp,?_⟩
  intro b bp
  obtain ⟨ε₀,εp,hp⟩:=v b bp
  exact ⟨min ε₀ η,lt_min εp ηp,min_le_right _ _,fun ε rep y hy i=>
    hp ε ⟨rep.1,rep.2.trans_le (min_le_left _ _)⟩ y (ball_subset_closedBall hy) i⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_genuine_old_extreme_roof_weak_equation_and_small_height_force_vanishing_of_all_three_own_first_columns_on_a_fixed_true_inner_ball
