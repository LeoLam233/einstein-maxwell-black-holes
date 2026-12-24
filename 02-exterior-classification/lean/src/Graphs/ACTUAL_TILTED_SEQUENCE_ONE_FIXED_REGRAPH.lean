import TOD4_GRAPH_ACTUAL_SMOOTH_VERTICAL_REGRAPH_R2

/-! Actual graph points may approach a limiting spacetime point
with both their heights and their spatial base varying. A single
fixed tilted chart still contains a common smaller ordinary ball
with the same unique graph sheets, without presuming a root on
the limiting vertical for every member. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actualGraph_tilted_compact_sequence_regraphs_on_one_fixed_smaller_ball
    (F : ℕ→ℝ×E→ℝ) (a : ℕ→E) (b : ℕ→ℝ) (x : E) (t R B : ℝ) (L : NNReal)
    (R₀ : 0<R) (B₀ : 0<B)
    (aLim : Tendsto a atTop (𝓝 x)) (bLim : Tendsto b atTop (𝓝 t))
    (H : ∀ᶠ j in atTop,
      F j (b j,a j)=0 ∧
      (∀ q∈Icc (t-B) (t+B)×ˢ ball x R,ContDiffAt ℝ ∞ (F j) q) ∧
      (∀ q∈Icc (t-B) (t+B)×ˢ ball x R,0<fderiv ℝ (F j) q (1,0)) ∧
      (∀ q∈Icc (t-B) (t+B)×ˢ ball x R,∀ v : E,
        0≤fderiv ℝ (F j) q ((L:ℝ)*‖v‖,v))) :
    ∃ r>0, ∀ᶠ j in atTop,∃ u : E→ℝ,
      ContDiffOn ℝ ∞ u (ball x r) ∧ LipschitzOnWith L u (ball x r) ∧
      a j∈ball x r ∧ u (a j)=b j ∧
      (∀ y∈ball x r,F j (u y,y)=0 ∧ |u y-t|<B/2) ∧
      (∀ y∈ball x r,∀ s∈Icc (t-B/4) (t+B/4),F j (s,y)=0→s=u y) := by
  let l : ℝ := L
  let r := min (R/4) (B/(16*(1+l)))
  have l₀ : 0≤l := L.coe_nonneg
  have r₀ : 0<r := lt_min (by positivity) (by positivity)
  have rR : r≤R/4 := min_le_left _ _
  have rB : r*(16*(1+l))≤B :=
    (le_div_iff₀ (by positivity : 0<16*(1+l))).mp (min_le_right _ _)
  have rB' : l*r≤B/16 := by
    nlinarith only [rB,r₀]
  have A : ∀ᶠ j in atTop,a j∈ball x r := aLim.eventually (ball_mem_nhds _ r₀)
  have C : ∀ᶠ j in atTop,b j∈ball t (B/4) := bLim.eventually (ball_mem_nhds _ (by positivity))
  refine ⟨r,r₀,?_⟩
  filter_upwards [H,A,C] with j H' A' C'
  have tb : |b j-t|<B/4 := by
    simpa only [mem_ball,Real.dist_eq] using C'
  have T₁ (y : ℝ) (Y : y∈Icc (b j-B/2) (b j+B/2)) : y∈Icc (t-B) (t+B) := by
    have E := abs_lt.mp tb
    exact ⟨by linarith only [Y.1,E.1,B₀],by linarith only [Y.2,E.2,B₀]⟩
  have T₂ (y : E) (Y : y∈ball (a j) (2*r)) : y∈ball x R := by
    have h := dist_triangle y (a j) x
    exact mem_ball.mpr (by linarith only [h,mem_ball.mp Y,mem_ball.mp A',rR,R₀])
  have Inc (q : ℝ×E) (Q : q∈Icc (b j-B/2) (b j+B/2)×ˢ ball (a j) (2*r)) :
      q∈Icc (t-B) (t+B)×ˢ ball x R := ⟨T₁ q.1 Q.1,T₂ q.2 Q.2⟩
  have e : 3*(L:ℝ)*(2*r)<B/2 := by
    change 3*l*(2*r)<B/2
    nlinarith only [rB',B₀]
  obtain ⟨u,U,Lu,ub,V,uniq⟩ := actualGraph_same_vertical_smooth_root_of_written_future_cone
    (F j) (a j) (b j) (2*r) (B/2) L (by positivity) (by positivity) e H'.1
      (fun q h=>H'.2.1 q (Inc q h)) (fun q h=>H'.2.2.1 q (Inc q h))
      (fun q h=>H'.2.2.2 q (Inc q h))
  have inc : ball x r⊆ball (a j) (2*r) := by
    intro y Y
    have h := dist_triangle y x (a j)
    rw [dist_comm x (a j)] at h
    exact mem_ball.mpr (by linarith only [h,mem_ball.mp Y,mem_ball.mp A'])
  refine ⟨u,U.mono inc,Lu.mono inc,A',ub,?_,?_⟩
  · intro y Y
    have h := V y (inc Y)
    have g : |u y-b j|≤l*(2*r) :=
      h.2.trans (mul_le_mul_of_nonneg_left (mem_ball.mp (inc Y)).le l₀)
    have d : |u y-t|≤|u y-b j|+|b j-t| := by
      convert abs_add_le (u y-b j) (b j-t) using 1
      ring
    exact ⟨h.1,by nlinarith only [g,d,tb,rB',B₀]⟩
  · intro y Y s S Z
    have tb' := abs_lt.mp tb
    apply uniq y (inc Y) s _ Z
    exact ⟨by linarith only [S.1,tb'.2],by linarith only [S.2,tb'.1]⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_tilted_compact_sequence_regraphs_on_one_fixed_smaller_ball
