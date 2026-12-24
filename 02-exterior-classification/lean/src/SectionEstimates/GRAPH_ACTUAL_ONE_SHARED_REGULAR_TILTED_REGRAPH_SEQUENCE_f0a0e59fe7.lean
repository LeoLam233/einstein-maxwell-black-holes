import TOD4_TOD5_GRAPH_ACTUAL_FIXED_TILTED_CONE_IS_PAID_BY_THE_SAME_ACTUAL_UNIT_NORMAL_ON_A_STATIONARY_GRAPH_R2

open Set Filter Function Metric
open scoped Topology ContDiff NNReal
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 2400000 in
/-- On a fixed compact tilted chart, the uniform regular timelike
observer and the actual on-graph unit normal pay the two cone
tests in the regraph theorem, without any lower bound on the
original Killing lapse along the sequence. Thus the same roots
have a common smaller physical tilted graph room before the
zero-lapse maximum argument. -/
theorem actualGraph_actual_stationary_graph_normals_pay_a_common_tilted_regraph_from_regular_observer_prices
    (u : ℕ→SpaceModel→ℝ) (O : Set SpaceModel)
    (X : (ℝ×SpaceModel)→SpaceModel×ℝ)
    (a : ℕ→SpaceModel) (b : ℕ→ℝ) (x : SpaceModel) (t R B : ℝ) (L : ℝ≥0)
    (R₀ : 0<R) (B₀ : 0<B)
    (aLim : Tendsto a atTop (𝓝 x)) (bLim : Tendsto b atTop (𝓝 t))
    (U : ∀ n y,y∈O→ContDiffAt ℝ ∞ (u n) y)
    (Xs : ∀ q∈Icc (t-B) (t+B)×ˢball x R,ContDiffAt ℝ ∞ X q)
    (XO : MapsTo (Prod.fst∘X) (Icc (t-B) (t+B)×ˢball x R) O)
    (roots : ∀ᶠ j in atTop,(X (b j,a j)).2=u j (X (b j,a j)).1)
    (g : ℕ→SpaceModel→ActualStationaryNativeBilinear) (n : ℕ→SpaceModel→SpaceModel×ℝ)
    (W : (ℝ×SpaceModel)→SpaceModel×ℝ)
    (η C : ℝ) (η0 : 0<η) (LC : C≤(L:ℝ)*(η/2))
    (price : ∀ᶠ j in atTop,∀ q∈Icc (t-B) (t+B)×ˢball x R,
      let y := (X q).1
      let A := g j y (n j y)
      let D := fderiv ℝ X q
      (∀ h : SpaceModel,A (h,fderiv ℝ (u j) y h)=0) ∧ 0< -A (0,1) ∧
      η≤ -A (W q) ∧ ‖A‖*‖D (1,0)-W q‖≤η/2 ∧
      (∀ h : SpaceModel,‖A (D (0,h))‖≤C*‖h‖)) :
    ∃ r>0,∀ᶠ j in atTop,∃ w : SpaceModel→ℝ,
      ContDiffOn ℝ ∞ w (ball x r) ∧ LipschitzOnWith L w (ball x r) ∧
      a j∈ball x r ∧ w (a j)=b j ∧
      (∀ y∈ball x r,(X (w y,y)).2=u j (X (w y,y)).1∧|w y-t|<B/2) ∧
      (∀ y∈ball x r,∀ s∈Icc (t-B/4) (t+B/4),(X (s,y)).2=u j (X (s,y)).1→s=w y) := by
  let K := Icc (t-B) (t+B)×ˢball x R
  have M (j : ℕ) (J : ∀ q∈K,
      let y := (X q).1
      let A := g j y (n j y)
      let D := fderiv ℝ X q
      (∀ h : SpaceModel,A (h,fderiv ℝ (u j) y h)=0)∧0< -A (0,1)∧
      η≤ -A (W q)∧‖A‖*‖D (1,0)-W q‖≤η/2∧
      (∀ h : SpaceModel,‖A (D (0,h))‖≤C*‖h‖))
      (q : ℝ×SpaceModel) (Q : q∈K) :
      let y := (X q).1
      let z := (y,u j y)
      0<fderiv ℝ (actualGraphStationaryNativeLevel (u j)) z (fderiv ℝ X q (1,0)) ∧
      ∀ v : SpaceModel,
        0≤fderiv ℝ (actualGraphStationaryNativeLevel (u j)) z (fderiv ℝ X q ((L:ℝ)*‖v‖,v)) := by
    obtain ⟨O',N,P,S,C'⟩ := J q Q
    exact actualGraph_actual_unit_normal_controls_fixed_tilted_vertical_and_spatial_cone
      (g j (X q).1) (n j (X q).1) (W q) (u j) (X q).1 (u j (X q).1)
      ((U j _ (XO Q)).differentiableAt (by simp)) O' N (fderiv ℝ X q) η C L η0 P S C' L.coe_nonneg LC
  exact actualGraph_fixed_tilted_closed_graph_regraphs_from_the_same_on_graph_stationary_conormal
    u O X a b x t R B L R₀ B₀ aLim bLim U Xs XO roots
    (price.mono fun j J q Q=>(M j J q Q).1)
    (price.mono fun j J q Q v=>(M j J q Q).2 v)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_actual_stationary_graph_normals_pay_a_common_tilted_regraph_from_regular_observer_prices

