import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_PATCH_TRANSPORT

/-! The Hölder overlap price is supplied by the actual compact
image of a physical cutoff, not by a fictitious globally
Lipschitz atlas. A uniform near-pair tube is chosen inside
the genuine overlap before any approximating load. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff
noncomputable section

theorem actualFilling_true_C1_chart_uniform_near_pair_tube
    (O K : Set SpaceModel) (Oo : IsOpen O) (Kc : IsCompact K) (ks : K⊆O)
    (a : SpaceModel→SpaceModel) (A : ContDiffOn ℝ 1 a O) :
    ∃ ε>0,∃ M≥0,∀ x∈K,∀ y : SpaceModel,‖x-y‖<ε→
      ‖a x-a y‖≤M*‖x-y‖ := by
  classical
  have D : ContinuousOn (fderiv ℝ a) O :=
    (A.fderiv_of_isOpen Oo (m:=0) (by norm_num)).continuousOn
  have Re (p : K) : ∃ R>0,ball p.val (3*R)⊆O ∧
      ∀ y∈ball p.val (3*R),‖fderiv ℝ a y‖≤‖fderiv ℝ a p.val‖+1 := by
    have H : ContinuousAt (fun y=>‖fderiv ℝ a y‖) p.val :=
      (D.continuousAt (Oo.mem_nhds (ks p.property))).norm
    have J : ∀ᶠ y in 𝓝 p.val,‖fderiv ℝ a y‖<‖fderiv ℝ a p.val‖+1 :=
      H.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨R,R₀,Rb⟩ := Metric.mem_nhds_iff.mp ((Oo.eventually_mem (ks p.property)).and J)
    refine ⟨R/3,by positivity,?_,?_⟩
    · intro y hy
      rw [show 3*(R/3)=R by ring] at hy
      exact (Rb hy).1
    · intro y hy
      rw [show 3*(R/3)=R by ring] at hy
      exact (Rb hy).2.le
  choose rad rad₀ into deriv using Re
  let V : K→Set SpaceModel := fun p=>ball p.val (rad p)
  have cover : K⊆⋃ p : K,V p := fun y hy=>
    mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (rad₀ ⟨y,hy⟩)⟩
  obtain ⟨N,cov⟩ := Kc.elim_finite_subcover V (fun _=>isOpen_ball) cover
  by_cases n : N.Nonempty
  · let ε := N.inf' n rad
    let m := fun i : K=>‖fderiv ℝ a i.val‖+1
    let M := N.sup' n m
    have ε₀ : 0<ε := (Finset.lt_inf'_iff _).2 (fun i _=>rad₀ i)
    have M₀ : 0≤M := by
      obtain ⟨i,hi⟩ := n
      exact (by dsimp [m]; positivity : 0≤m i).trans (Finset.le_sup' m hi)
    refine ⟨ε,ε₀,M,M₀,?_⟩
    intro x hx y yx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cov hx)
    obtain ⟨hpN,hxP⟩ := mem_iUnion.mp hp
    have eR : ε≤rad p := Finset.inf'_le _ hpN
    have x0 := mem_ball.mp hxP
    have xR : x∈closedBall p.val (2*rad p) := mem_closedBall.mpr (by linarith only [x0,rad₀ p])
    have yR : y∈closedBall p.val (2*rad p) := by
      apply mem_closedBall.mpr
      have Y : dist y x<ε := by rw [dist_eq_norm,norm_sub_rev]; exact yx
      linarith only [dist_triangle y x p.val,Y,x0,eR]
    have inc : closedBall p.val (2*rad p)⊆ball p.val (3*rad p) :=
      closedBall_subset_ball (by linarith only [rad₀ p])
    have dd (v : SpaceModel) (hv : v∈closedBall p.val (2*rad p)) : DifferentiableAt ℝ a v :=
      (A.contDiffAt (Oo.mem_nhds (into p (inc hv)))).differentiableAt (by norm_num)
    have bb (v : SpaceModel) (hv : v∈closedBall p.val (2*rad p)) : ‖fderiv ℝ a v‖≤M :=
      (deriv p v (inc hv)).trans (Finset.le_sup' m hpN)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le dd bb (convex_closedBall _ _) yR xR
  · refine ⟨1,zero_lt_one,0,le_rfl,?_⟩
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cov hx)
    obtain ⟨hpN,_⟩ := mem_iUnion.mp hp
    exact (n ⟨p,hpN⟩).elim

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_C1_chart_uniform_near_pair_tube