import TOD2_NORM_RADIAL_KID_VANISHING_ENDPOINT
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! C30R L361–373. The small radius is chosen once,
and the initial outer sphere is compact; the proof therefore
gives a bound common to every direction and arbitrary upper end. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2600000

theorem norm_KID_pick_absorption_radius (α C R₀ : ℝ) (ha : 0<α) :
    ∃R, R₀<R ∧ 0<R ∧ ((C^2+C)*(R^(-α)/α)+C*R^(-α))≤1/2 := by
  have tend : Tendsto (fun r:ℝ=>((C^2+C)/α+C)*r^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop ha).const_mul ((C^2+C)/α+C)
  have H := tend.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨R,Q,B⟩ := ((eventually_ge_atTop (max (R₀+1) 1)).and H).exists
  have L₁ := (le_max_left (R₀+1) (1:ℝ)).trans Q
  have L₂ := (le_max_right (R₀+1) (1:ℝ)).trans Q
  refine ⟨R,by linarith only [L₁],zero_lt_one.trans_le L₂,?_⟩
  calc
    _ = ((C^2+C)/α+C)*R^(-α) := by ring
    _ ≤ _ := B.le

theorem norm_KID_actual_directed_ray_data
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E→F) (L : E→G) (R₀ R α C : ℝ) (R₀R : R₀<R) (hR : 0<R)
    (all : ∀x:E,R₀<‖x‖→
      (ContDiffAt ℝ 1 T x ∧ ContDiffAt ℝ 1 L x) ∧
      ‖fderiv ℝ T x‖≤C*‖L x‖+C*‖x‖^(-1-α:ℝ)*‖T x‖ ∧
      ‖fderiv ℝ L x‖≤C*‖x‖^(-2-α:ℝ)*‖T x‖+C*‖x‖^(-1-α:ℝ)*‖L x‖)
    (u : E) (unit : ‖u‖=1) :
    let P : ℝ→E := fun r=>r • u
    let Tr := T∘P
    let Lr := L∘P
    let dT := fun r=>fderiv ℝ T (P r) u
    let dL := fun r=>fderiv ℝ L (P r) u
    (ContinuousOn Tr (Ici R) ∧ ContinuousOn Lr (Ici R)) ∧
    (ContinuousOn dT (Ici R) ∧ ContinuousOn dL (Ici R)) ∧
    (∀r≥R,HasDerivAt Tr (dT r) r ∧ HasDerivAt Lr (dL r) r) ∧
    (∀r≥R,‖dT r‖≤C*‖Lr r‖+C*r^(-1-α:ℝ)*‖Tr r‖ ∧
      ‖dL r‖≤C*r^(-2-α:ℝ)*‖Tr r‖+C*r^(-1-α:ℝ)*‖Lr r‖) := by
  intro P Tr Lr dT dL
  have n (r : ℝ) (hr : r∈Ici R) : ‖P r‖=r := by
    dsimp [P]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hR.trans_le hr),unit,mul_one]
  have cn : Continuous P := continuous_id.smul continuous_const
  have geom (r : ℝ) (hr : r∈Ici R) := all (P r) (by rw [n r hr];exact R₀R.trans_le hr)
  have evF : Continuous (fun D:E→L[ℝ]F=>D u) := (ContinuousLinearMap.apply ℝ F u).continuous
  have evG : Continuous (fun D:E→L[ℝ]G=>D u) := (ContinuousLinearMap.apply ℝ G u).continuous
  refine ⟨⟨fun r hr=>((geom r hr).1.1.continuousAt.comp cn.continuousAt).continuousWithinAt,
    fun r hr=>((geom r hr).1.2.continuousAt.comp cn.continuousAt).continuousWithinAt⟩,⟨?_,?_⟩,?_,?_⟩
  · intro r hr
    have C₁ := ((geom r hr).1.1.fderiv_right (m:=0) (by simp)).continuousAt
    exact (evF.continuousAt.comp (C₁.comp cn.continuousAt)).continuousWithinAt
  · intro r hr
    have C₁ := ((geom r hr).1.2.fderiv_right (m:=0) (by simp)).continuousAt
    exact (evG.continuousAt.comp (C₁.comp cn.continuousAt)).continuousWithinAt
  · intro r hr
    have dp := (hasDerivAt_id' r).smul_const u
    rw [one_smul] at dp
    exact ⟨((geom r hr).1.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r dp,
      ((geom r hr).1.2.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r dp⟩
  · intro r hr
    have ht := ((fderiv ℝ T (P r)).le_opNorm u)
    have hl := ((fderiv ℝ L (P r)).le_opNorm u)
    rw [unit,mul_one] at ht hl
    have a := (geom r hr).2.1
    have b := (geom r hr).2.2
    rw [n r hr] at a b
    exact ⟨ht.trans a,hl.trans b⟩

theorem norm_KID_uniform_same_end_ray_growth
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : E→F) (L : E→G) (R₀ α C : ℝ) (ha : 0<α) (hC : 0≤C)
    (e : E) (he : ‖e‖=1)
    (all : ∀x:E,R₀<‖x‖→
      (ContDiffAt ℝ 1 T x ∧ ContDiffAt ℝ 1 L x) ∧
      ‖fderiv ℝ T x‖≤C*‖L x‖+C*‖x‖^(-1-α:ℝ)*‖T x‖ ∧
      ‖fderiv ℝ L x‖≤C*‖x‖^(-2-α:ℝ)*‖T x‖+C*‖x‖^(-1-α:ℝ)*‖L x‖) :
    ∃R>R₀,0<R ∧ ∃B≥0,∀u:E,‖u‖=1→∀r≥R,‖T (r • u)‖/r+‖L (r • u)‖≤B := by
  obtain ⟨R,R₀R,hR,small⟩ := norm_KID_pick_absorption_radius α C R₀ ha
  let sph := Metric.sphere (0:E) 1
  let Init := fun u:E=>‖T (R • u)‖/R+(1+C)*‖L (R • u)‖
  have m (u : E) : u∈sph ↔ ‖u‖=1 := by simp [sph]
  have cont : ContinuousOn Init sph := by
    intro u hu
    have w : ‖R • u‖=R := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,(m u).mp hu,mul_one]
    have G := all (R • u) (by simpa only [w] using R₀R)
    have q : ContinuousAt (fun v:E=>R • v) u := (continuous_const.smul continuous_id).continuousAt
    exact ((((G.1.1.continuousAt.comp q).norm.div_const R).add
      ((G.1.2.continuousAt.comp q).norm.const_mul (1+C)))).continuousWithinAt
  obtain ⟨w,hw,hwmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    (show sph.Nonempty from ⟨e,(m e).mpr he⟩) cont
  refine ⟨R,R₀R,hR,2*Init w,by dsimp [Init];positivity,?_⟩
  intro u hu r hr
  have D := norm_KID_actual_directed_ray_data T L R₀ R α C R₀R hR all u hu
  have inc : Icc R r⊆Ici R := fun _ v=>v.1
  have bound := original_killing_finite_ray_absorbed (fun t:ℝ=>T (t • u))
    (fun t:ℝ=>fderiv ℝ T (t • u) u) (fun t:ℝ=>L (t • u)) (fun t:ℝ=>fderiv ℝ L (t • u) u)
    α R r C ha hR hr hC small (D.1.1.mono inc) (D.2.1.1.mono inc)
    (D.1.2.mono inc) (D.2.1.2.mono inc) (fun t ht=>(D.2.2.1 t ht.1.le).1)
    (fun t ht=>(D.2.2.1 t ht.1.le).2) (fun t ht=>(D.2.2.2 t ht.1).1)
    (fun t ht=>(D.2.2.2 t ht.1).2) R ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩
  exact bound.trans (mul_le_mul_of_nonneg_left (hwmax ((m u).mpr hu)) (by norm_num))

end
end EMClassification
#print axioms EMClassification.norm_KID_pick_absorption_radius
#print axioms EMClassification.norm_KID_actual_directed_ray_data
#print axioms EMClassification.norm_KID_uniform_same_end_ray_growth

