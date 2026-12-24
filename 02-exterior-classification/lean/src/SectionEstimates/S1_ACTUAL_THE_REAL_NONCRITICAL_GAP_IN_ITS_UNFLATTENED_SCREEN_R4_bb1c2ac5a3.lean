import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SIGNED_VISIBLE_GAP_FLATTENS_ITS_OWN_SCREEN_BY_AN_IDENTITY_JET_CHART_R2
import TOD4_TOD5_S1_ACTUAL_CLOSED_VISIBLE_BASE_IS_EXACTLY_THE_CLOSURE_OF_ITS_POSITIVE_GAP_IN_THE_SAME_REAL_TRANSVERSE_WINDOW_R2
import TOD4_TOD5_S1_ACTUAL_ONE_LOCAL_WEAK_LIPSCHITZ_PRICE_PASSES_TO_THE_SAME_FLATTENED_CLOSED_VISIBLE_HALF_SCREEN_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 6200000 in
/-- At the real corner, the local weak slope bound is first
integrated on straight segments in the flattened one-sided
screen. The resulting Lipschitz bound is then transferred back
to the original native chart, ready for native inward sampling.
The weak height is never differentiated at a collapsed corner
and no conormal or original label is changed by the transport. -/
theorem actualS1_same_true_weak_lipschitz_price_reaches_the_closed_visible_patch_in_the_original_unflattened_chart
    (O : Set SpaceModel) (Oo : IsOpen O)
    (h u : SpaceModel→ℝ) (p : SpaceModel) (pO : p∈O)
    (S : ContDiffAt ℝ ∞ h p) (zero : h p=0) (regular : fderiv ℝ h p≠0)
    (uC : ContinuousOn u (O∩{x|0≤h x}))
    (L : NNReal)
    (localLip : ∀ z∈O∩{x|0<h x},∃ r>0,LipschitzOnWith L u ((O∩{x|0<h x})∩ball z r)) :
    ∃ r>0,ball p r⊆O∧
      ∃ K : NNReal,LipschitzOnWith K u (ball p r∩{x|0≤h x}) := by
  obtain ⟨e,pE,E₀,_,FS,IS,read⟩ :=
    actualS1_true_noncritical_visible_gap_has_its_own_local_smooth_halfspace_straightening_with_identity_jet
      h p zero S regular
  let A := fderiv ℝ h p
  have Z : (0:SpaceModel)∈e.target := E₀ ▸ e.map_source pE
  have back : e.symm 0=p := by rw [←E₀,e.left_inv pE]
  obtain ⟨I,N,Nn,IL⟩ := (IS.of_le (by simp : (1:WithTop ENat)≤∞)).exists_lipschitzOnWith
  have dest : ∀ᶠ z in 𝓝 (0:SpaceModel),z∈e.target∧e.symm z∈O∧z∈N := by
    have c := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds Z)
    filter_upwards [e.open_target.eventually_mem Z,c.tendsto.eventually
      (show O∈𝓝 (e.symm 0) by rw [back]; exact Oo.mem_nhds pO),Nn] with z a b c
    exact ⟨a,b,c⟩
  obtain ⟨R,R₀,RN⟩ := Metric.mem_nhds_iff.mp dest
  let r := R/2
  have r₀ : 0<r := half_pos R₀
  have near : closedBall (0:SpaceModel) r⊆ball 0 R := closedBall_subset_ball (half_lt_self R₀)
  let V := ball (0:SpaceModel) r∩{z : SpaceModel|0<A z}
  have Vo : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const A.continuous)
  have Vball : closure V⊆closedBall (0:SpaceModel) r :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  have Vside : closure V⊆{z : SpaceModel|0≤A z} :=
    closure_minimal (fun z Z=>show 0≤A z from (show 0<A z from Z.2).le) (isClosed_le continuous_const A.continuous)
  have vconv : Convex ℝ V := (convex_ball _ _).inter (by
    intro z W w X a b a₀ b₀ same
    have W' : 0<A z := W
    have X' : 0<A w := X
    change 0<A (a•z+b•w)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    by_cases q : 0<a
    · exact add_pos_of_pos_of_nonneg (mul_pos q W') (mul_nonneg b₀ X'.le)
    · have bp : 0<b := by linarith only [same,le_of_not_gt q]
      exact add_pos_of_nonneg_of_pos (mul_nonneg a₀ W'.le) (mul_pos bp X'))
  have trueRead (z : SpaceModel) (Z : z∈closedBall (0:SpaceModel) r) : A z=h (e.symm z) := by
    have zT := (RN (near Z)).1
    have eq := read (e.symm z) (e.map_target zT)
    rwa [e.right_inv zT] at eq
  let w := u∘e.symm
  have wC : ContinuousOn w (closure V) :=
    uC.comp (e.continuousOn_symm.mono (fun _ Z=>(RN (near (Vball Z))).1)) (fun z Z=>by
      refine ⟨(RN (near (Vball Z))).2.1,?_⟩
      change 0≤h (e.symm z)
      rw [←trueRead z (Vball Z)]
      exact Vside Z)
  have loc (z : SpaceModel) (Z : z∈V) : ∃ b>0,LipschitzOnWith (L*I) w (V∩ball z b) := by
    have B : z∈closure V := subset_closure Z
    have zT := (RN (near (Vball B))).1
    have zO := (RN (near (Vball B))).2.1
    have za : 0<h (e.symm z) := (trueRead z (Vball B)) ▸ Z.2
    obtain ⟨s,s₀,uP⟩ := localLip (e.symm z) ⟨zO,za⟩
    have c := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds zT)
    have ev : ∀ᶠ q in 𝓝 z,e.symm q∈ball (e.symm z) s :=
      c.tendsto.eventually (ball_mem_nhds _ s₀)
    obtain ⟨b,b₀,bV⟩ := Metric.mem_nhds_iff.mp ev
    refine ⟨b,b₀,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x X y Y
    have word (x : SpaceModel) (X : x∈V∩ball z b) :
        e.symm x∈(O∩{z|0<h z})∩ball (e.symm z) s := by
      have xB := Vball (subset_closure X.1)
      refine ⟨⟨(RN (near xB)).2.1,?_⟩,bV X.2⟩
      change 0<h (e.symm x)
      rw [←trueRead x xB]
      exact X.1.2
    have o (x : SpaceModel) (X : x∈V) : x∈N := (RN (near (Vball (subset_closure X)))).2.2
    have estimate := (uP.dist_le_mul _ (word x X) _ (word y Y)).trans
      (mul_le_mul_of_nonneg_left (IL.dist_le_mul x (o x X.1) y (o y Y.1)) L.property)
    simpa only [w,Function.comp_apply,NNReal.coe_mul,mul_assoc] using estimate
  have wL := actualS1_same_local_weak_height_price_extends_from_flat_positive_screen_to_its_true_relative_closure
    V vconv w wC (L*I) loc
  obtain ⟨J,N',hn,JL⟩ := (FS.of_le (by simp : (1:WithTop ENat)≤∞)).exists_lipschitzOnWith
  have nb : ∀ᶠ z in 𝓝 p,z∈O∧z∈e.source∧e z∈ball (0:SpaceModel) r∧z∈N' := by
    have goal : ball (0:SpaceModel) r∈𝓝 (e p) := E₀.symm ▸ ball_mem_nhds _ r₀
    filter_upwards [Oo.eventually_mem pO,e.open_source.eventually_mem pE,FS.continuousAt.tendsto.eventually goal,hn]
      with z zo ze zB zN
    exact ⟨zo,ze,zB,zN⟩
  obtain ⟨δ,δ₀,δN⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨δ,δ₀,fun _ Z=>(δN Z).1,(L*I)*J,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x X y Y
  have vis (z : SpaceModel) (Z : z∈ball p δ∩{x|0≤h x}) : e z∈closure V := by
    have U := δN Z.1
    apply (actualS1_genuine_open_positive_gap_has_exact_closed_visible_base_in_the_same_window
      (ball (0:SpaceModel) r) isOpen_ball A A.continuous.continuousOn
      (fun q _ _=>⟨A.differentiableAt,by rw [A.hasFDerivAt.fderiv]; exact regular⟩) (e z) U.2.2.1).mpr
    exact (read z U.2.1).symm ▸ Z.2
  have compare := (wL.dist_le_mul _ (vis x X) _ (vis y Y)).trans
    (mul_le_mul_of_nonneg_left (JL.dist_le_mul x (δN X.1).2.2.2 y (δN Y.1).2.2.2) (L*I).property)
  have xR : w (e x)=u x := congrArg u (e.left_inv (δN X.1).2.1)
  have yR : w (e y)=u y := congrArg u (e.left_inv (δN Y.1).2.1)
  simpa only [xR,yR,NNReal.coe_mul,mul_assoc] using compare

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_true_weak_lipschitz_price_reaches_the_closed_visible_patch_in_the_original_unflattened_chart
