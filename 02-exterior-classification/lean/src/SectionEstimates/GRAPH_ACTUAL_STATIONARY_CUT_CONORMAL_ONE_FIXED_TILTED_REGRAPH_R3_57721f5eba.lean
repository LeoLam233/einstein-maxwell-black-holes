import TOD4_GRAPH_ACTUAL_TILTED_SEQUENCE_ONE_FIXED_REGRAPH
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The real graph defining function in the stationary product:
the same height derivative occurs on the entire orbit. -/
def actualGraphStationaryNativeLevel (u : SpaceModel→ℝ) (q : SpaceModel×ℝ) : ℝ :=
  q.2-u q.1

theorem actualGraph_same_stationary_level_differential_is_constant_along_each_true_orbit
    (u : SpaceModel→ℝ) (b : SpaceModel) (t : ℝ) (D : DifferentiableAt ℝ u b) :
    HasFDerivAt (actualGraphStationaryNativeLevel u)
      (ContinuousLinearMap.snd ℝ SpaceModel ℝ -
        (fderiv ℝ u b).comp (ContinuousLinearMap.fst ℝ SpaceModel ℝ)) (b,t) := by
  exact (ContinuousLinearMap.snd ℝ SpaceModel ℝ).hasFDerivAt.sub
    (D.hasFDerivAt.comp (b,t) (ContinuousLinearMap.fst ℝ SpaceModel ℝ).hasFDerivAt)

set_option maxHeartbeats 1700000 in
/-- The derivative controls for the fixed tilted regraph are paid by
the stationary conormal **only on the original graph**, not by an
additional extrapolated angle bound on the full box. The true chart
columns are transported to the base and tested there. -/
theorem actualGraph_fixed_tilted_closed_graph_regraphs_from_the_same_on_graph_stationary_conormal
    (u : ℕ→SpaceModel→ℝ) (O : Set SpaceModel)
    (X : (ℝ×SpaceModel)→SpaceModel×ℝ)
    (a : ℕ→SpaceModel) (b : ℕ→ℝ) (x : SpaceModel) (t R B : ℝ) (L : NNReal)
    (R₀ : 0<R) (B₀ : 0<B)
    (aLim : Tendsto a atTop (𝓝 x)) (bLim : Tendsto b atTop (𝓝 t))
    (U : ∀ n y,y∈O→ContDiffAt ℝ ∞ (u n) y)
    (Xs : ∀ q∈Icc (t-B) (t+B)×ˢball x R,ContDiffAt ℝ ∞ X q)
    (XO : MapsTo (Prod.fst∘X) (Icc (t-B) (t+B)×ˢball x R) O)
    (roots : ∀ᶠ j in atTop,(X (b j,a j)).2=u j (X (b j,a j)).1)
    (vertical : ∀ᶠ j in atTop,∀ q∈Icc (t-B) (t+B)×ˢball x R,
      0<fderiv ℝ (actualGraphStationaryNativeLevel (u j)) ((X q).1,u j (X q).1)
          (fderiv ℝ X q (1,0)))
    (cone : ∀ᶠ j in atTop,∀ q∈Icc (t-B) (t+B)×ˢball x R,∀ v : SpaceModel,
      0≤fderiv ℝ (actualGraphStationaryNativeLevel (u j)) ((X q).1,u j (X q).1)
          (fderiv ℝ X q ((L:ℝ)*‖v‖,v))) :
    ∃ r>0,∀ᶠ j in atTop,∃ w : SpaceModel→ℝ,
      ContDiffOn ℝ ∞ w (ball x r) ∧ LipschitzOnWith L w (ball x r) ∧
      a j∈ball x r ∧ w (a j)=b j ∧
      (∀ y∈ball x r,(X (w y,y)).2=u j (X (w y,y)).1∧|w y-t|<B/2) ∧
      (∀ y∈ball x r,∀ s∈Icc (t-B/4) (t+B/4),(X (s,y)).2=u j (X (s,y)).1→s=w y) := by
  let G := fun j=>actualGraphStationaryNativeLevel (u j)∘X
  let K := Icc (t-B) (t+B)×ˢball x R
  have smooth (j : ℕ) (q : ℝ×SpaceModel) (Q : q∈K) : ContDiffAt ℝ ∞ (G j) q := by
    have H : ContDiffAt ℝ ∞ (fun y : SpaceModel×ℝ=>u j y.1) (X q) :=
      (U j _ (XO Q)).comp (X q) contDiffAt_fst
    have S : ContDiffAt ℝ ∞ (actualGraphStationaryNativeLevel (u j)) (X q) :=
      contDiffAt_snd.sub H
    exact S.comp q (Xs q Q)
  have deriv (j : ℕ) (q : ℝ×SpaceModel) (Q : q∈K) (v : ℝ×SpaceModel) :
      fderiv ℝ (G j) q v=
        fderiv ℝ (actualGraphStationaryNativeLevel (u j)) ((X q).1,u j (X q).1) (fderiv ℝ X q v) := by
    have D : DifferentiableAt ℝ (u j) (X q).1 := (U j _ (XO Q)).differentiableAt (by simp)
    have E := actualGraph_same_stationary_level_differential_is_constant_along_each_true_orbit (u j) (X q).1 (X q).2 D
    have E' := actualGraph_same_stationary_level_differential_is_constant_along_each_true_orbit (u j) (X q).1
      (u j (X q).1) D
    change HasFDerivAt (actualGraphStationaryNativeLevel (u j)) _ (X q) at E
    rw [(E.comp q ((Xs q Q).differentiableAt (by simp)).hasFDerivAt).fderiv,
      E'.fderiv,ContinuousLinearMap.comp_apply]
  have data : ∀ᶠ j in atTop,
      G j (b j,a j)=0 ∧
      (∀ q∈K,ContDiffAt ℝ ∞ (G j) q) ∧
      (∀ q∈K,0<fderiv ℝ (G j) q (1,0)) ∧
      (∀ q∈K,∀ v : SpaceModel,0≤fderiv ℝ (G j) q ((L:ℝ)*‖v‖,v)) := by
    filter_upwards [roots,vertical,cone] with j J₀ J₁ J₂
    refine ⟨sub_eq_zero.mpr J₀,smooth j,fun q Q=>?_,fun q Q v=>?_⟩
    · rw [deriv j q Q]
      exact J₁ q Q
    · rw [deriv j q Q]
      exact J₂ q Q v
  obtain ⟨r,r0,R'⟩ := actualGraph_tilted_compact_sequence_regraphs_on_one_fixed_smaller_ball
    G a b x t R B L R₀ B₀ aLim bLim data
  refine ⟨r,r0,?_⟩
  filter_upwards [R'] with j J
  obtain ⟨w,W,LW,A,B,read,unique⟩ := J
  exact ⟨w,W,LW,A,B,fun y Y=>⟨sub_eq_zero.mp (read y Y).1,(read y Y).2⟩,
    fun y Y s S H=>unique y Y s S (sub_eq_zero.mpr H)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_stationary_level_differential_is_constant_along_each_true_orbit
#print axioms EMClassification.Tod4.actualGraph_fixed_tilted_closed_graph_regraphs_from_the_same_on_graph_stationary_conormal
