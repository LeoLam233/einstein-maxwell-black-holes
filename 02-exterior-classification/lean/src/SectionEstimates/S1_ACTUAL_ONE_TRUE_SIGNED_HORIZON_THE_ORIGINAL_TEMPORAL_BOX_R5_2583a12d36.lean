import INPUT_FOUNDATION
import TOD6_OTHER_END_ACTUAL_ORIGINAL_AXIS_ROOT_SLOPE_R3
import TOD6_OTHER_END_ACTUAL_CENTER_PRESSURE_VERTICAL_POSITIVE_WINDOW

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1500000 in
/-- A genuine signed horizon defining function, increasing in
the actual temporal box, gives its exact smooth height and the
true sign throughout one smaller product. The fixed temporal
radius can be reduced first, before choosing the common smaller
spatial radius. -/
theorem actualS1_true_increasing_horizon_constraint_pays_exact_smooth_height_and_sign_on_temporal_product
    (D : SpaceModel×ℝ→ℝ) (p : SpaceModel) (a : ℝ)
    (Z : D (p,a)=0) (S : ContDiffAt ℝ ∞ D (p,a))
    (smooth : ∀ᶠ q in 𝓝 (p,a),ContDiffAt ℝ ∞ D q)
    (P : 0<fderiv ℝ D (p,a) (0,1)) :
    ∃ h : SpaceModel→ℝ,h p=a ∧ (∀ v : SpaceModel,
        fderiv ℝ h p v= -fderiv ℝ D (p,a) (v,0)/fderiv ℝ D (p,a) (0,1)) ∧
      ∃ R>0,∀ ρ∈Ioc (0:ℝ) R,∃ r>0,ContDiffOn ℝ ∞ h (ball p r) ∧
        ∀ y∈ball p r,h y∈Ioo (a-ρ) (a+ρ)∧D (y,h y)=0 ∧
          ∀ t∈Ioo (a-ρ) (a+ρ),(0<D (y,t)↔h y<t)∧(D (y,t)=0↔h y=t) := by
  obtain ⟨h,hp,hS,hZ,H⟩ := other_end_actual_original_axis_root_has_same_slope D p a Z S P
  have A : ContinuousAt (fun q=>fderiv ℝ D q (0,1)) (p,a) :=
    ((S.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt
  obtain ⟨R,R0,B⟩ := Metric.mem_nhds_iff.mp (smooth.and (A.eventually (Ioi_mem_nhds P)))
  let R' := R/2
  have R'0 : 0<R' := half_pos R0
  refine ⟨h,hp,H,R',R'0,?_⟩
  intro ρ T
  let I := Ioo (a-ρ) (a+ρ)
  have Io : IsOpen I := isOpen_Ioo
  have aI : a∈I := ⟨sub_lt_self _ T.1,lt_add_of_pos_right _ T.1⟩
  have close : ∀ᶠ y in 𝓝 p,h y∈I := hS.continuousAt.tendsto.eventually
    (by rw [hp]; exact Io.eventually_mem aI)
  obtain ⟨r,r0,C⟩ := Metric.mem_nhds_iff.mp (close.and (hZ.and (ball_mem_nhds p R0)))
  have allowed (y : SpaceModel) (Y : y∈ball p r) (t : ℝ) (T' : t∈I) :
      ContDiffAt ℝ ∞ D (y,t) ∧ 0<fderiv ℝ D (y,t) (0,1) := by
    apply B
    change max (dist y p) (dist t a)<R
    apply max_lt_iff.mpr
    refine ⟨(C Y).2.2,?_⟩
    rw [Real.dist_eq,abs_lt]
    exact ⟨by dsimp [I,R'] at *; linarith only [R0,T.2,T'.1],
      by dsimp [I,R'] at *; linarith only [R0,T.2,T'.2]⟩
  have vert (y : SpaceModel) (t : ℝ) : HasDerivAt (fun z : ℝ => (y,z)) (0,1) t := by
    have V : HasFDerivAt (fun z : ℝ => (y,z))
        ((ContinuousLinearMap.toSpanSingleton ℝ (0 : SpaceModel)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) t :=
      (hasDerivAt_const t y).hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt
    simpa using V.hasDerivAt
  have mono (y : SpaceModel) (Y : y∈ball p r) : StrictMonoOn (fun z=>D (y,z)) I := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t T'
      obtain ⟨q,_⟩ := allowed y Y t T'
      exact ((q.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (vert y t)).continuousAt.continuousWithinAt
    · intro t T'
      have T'' : t∈I := interior_subset T'
      obtain ⟨q,Q⟩ := allowed y Y t T''
      change 0<deriv (D∘Prod.mk y) t
      rw [((q.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (vert y t)).deriv]
      exact Q
  refine ⟨r,r0,?_,?_⟩
  · intro y Y
    have hI := (C Y).1
    have yz := (C Y).2.1
    obtain ⟨b,by',bS,Bz,_⟩ := other_end_actual_original_axis_root_has_same_slope
      D y (h y) yz (allowed y Y (h y) hI).1 (allowed y Y (h y) hI).2
    have nearB : ∀ᶠ x in 𝓝 y,b x∈I := bS.continuousAt.tendsto.eventually
      (by rw [by']; exact Io.eventually_mem hI)
    have same : h=ᶠ[𝓝 y] b := by
      filter_upwards [isOpen_ball.eventually_mem Y,nearB,Bz] with x X B Z
      exact (mono x X).injOn (C X).1 B ((C X).2.1.trans Z.symm)
    exact (bS.congr_of_eventuallyEq same).contDiffWithinAt
  · intro y Y
    obtain ⟨hI,hz,_⟩ := C Y
    refine ⟨hI,hz,fun t T'=>⟨?_,?_⟩⟩
    · constructor
      · intro L
        by_contra H'
        rcases lt_or_eq_of_le (le_of_not_gt H') with C'|E'
        · have N : D (y,t)<D (y,h y) := mono y Y T' hI C'
          rw [hz] at N
          exact (not_lt_of_ge L.le) N
        · have H : 0<D (y,h y) := E' ▸ L
          rw [hz] at H
          exact (lt_irrefl _ H)
      · intro L
        have E : D (y,h y)<D (y,t) := mono y Y hI T' L
        rwa [hz] at E
    · exact ⟨fun L=>(mono y Y).injOn hI T' (hz.trans L.symm),fun L=>L ▸ hz⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_increasing_horizon_constraint_pays_exact_smooth_height_and_sign_on_temporal_product
