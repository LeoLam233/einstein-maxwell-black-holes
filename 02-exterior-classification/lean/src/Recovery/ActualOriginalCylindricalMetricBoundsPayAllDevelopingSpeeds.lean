import integration_tod3.RecoveryActualUnmarkedOuterDevelopmentFromSameGram
import integration_tod3.RecoveryActualInnerUniformLimit
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin

/-! Measure each radial/angular path in whichever *physical* chart
contains the point. N²h=DYᵀDY converts the original h-speed and
lapse estimates into an estimate on the derivative of the actual
development. No angular registration or a global spin frame is needed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {B:Type*} [TopologicalSpace B]

def actualRecoveryOriginalMetricPathSpeedAt (A:ActualSpatialMetricAtlas B) (g:ℝ→B) (t L:ℝ) : Prop :=
  ContinuousAt g t ∧ ∃(p:B) (v:SpaceModel),g t∈(A.chart p).source ∧
    ContDiffAt ℝ 2 ((A.chart p) ∘ g) t ∧ HasDerivAt ((A.chart p) ∘ g) v t ∧
    endMatrixPair (A.metric p ((A.chart p) (g t))) v v≤L^2

theorem actual_recovery_true_native_path_speed_through_any_physical_development
    (A:ActualSpatialMetricAtlas B) (N:B→ℝ) (Y:B→SpaceModel)
    (reg:∀p z,z∈(A.chart p).target→ContDiffAt ℝ ∞ (Y ∘ (A.chart p).symm) z ∧
       (actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z).transpose*
       actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z=(N ((A.chart p).symm z))^2 • A.metric p z)
    (g:ℝ→B) (t L:ℝ) (L0:0≤L) (N0:0≤N (g t))
    (path:actualRecoveryOriginalMetricPathSpeedAt A g t L) :
    ContDiffAt ℝ 2 (Y ∘ g) t ∧ ‖deriv (Y ∘ g) t‖≤N (g t)*L := by
  obtain ⟨gc,p,v,px,cs,dv,bnd⟩:=path
  let w:=A.chart p
  let F:=Y ∘ w.symm
  let y:=w (g t)
  have yt : y∈w.target := w.map_source px
  obtain ⟨fs,gram⟩:=reg p y yt
  have eq : (Y ∘ g)=ᶠ[𝓝 t](F ∘ (w ∘ g)) :=
    (gc.eventually (w.open_source.eventually_mem px)).mono (fun s hs=>congrArg Y (w.left_inv hs).symm)
  have sc : ContDiffAt ℝ 2 (Y ∘ g) t := ((fs.of_le (by simp)).comp t cs).congr_of_eventuallyEq eq
  have drv : deriv (Y ∘ g) t=fderiv ℝ F y v :=
    (((fs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dv).congr_of_eventuallyEq eq).deriv
  have E:=actual_recovery_unmarked_Gram_reads_norm_on_true_vectors F y _ gram v
  rw [show w.symm y=g t from w.left_inv px] at E
  have scale (c:ℝ) (h:SpinRealMatrix) : endMatrixPair (c • h) v v=c*endMatrixPair h v v := by
    unfold endMatrixPair
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [scale] at E
  refine ⟨sc,?_⟩
  rw [drv]
  have mul:=mul_le_mul_of_nonneg_left bnd (sq_nonneg (N (g t)))
  have sq : ‖fderiv ℝ F y v‖^2≤(N (g t)*L)^2 := by rw [E,mul_pow];exact mul
  nlinarith only [sq,norm_nonneg (fderiv ℝ F y v),mul_nonneg N0 L0]

theorem actual_recovery_original_cylinder_metric_delivers_same_uniform_point
    {Ω:Type*} (A:ActualSpatialMetricAtlas B) (N:B→ℝ) (np:∀q,0<N q) (Y:B→SpaceModel)
    (reg:∀p z,z∈(A.chart p).target→ContDiffAt ℝ ∞ (Y ∘ (A.chart p).symm) z ∧
       (actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z).transpose*
       actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z=(N ((A.chart p).symm z))^2 • A.metric p z)
    (cyl:ℝ→Ω→B) (a:Ω) (s₀ C R L σ:ℝ) (C0:0≤C) (R0:0≤R) (L0:0≤L) (sp:0<σ)
    (lapse:∀s,s≥s₀→∀b,N (cyl s b)≤C*Real.exp ((-σ)*s))
    (ray:∀s,s≥s₀→actualRecoveryOriginalMetricPathSpeedAt A (fun t=>cyl t a) s R)
    (arcs:∀s,s≥s₀→∀b,∃(g:ℝ→B),g 0=cyl s a ∧ g 1=cyl s b ∧ ∀t∈Icc (0:ℝ) 1,
      (∃z,g t=cyl s z) ∧ actualRecoveryOriginalMetricPathSpeedAt A g t L) :
    ∃p:SpaceModel,
      (∀s,s≥s₀→∀b,‖Y (cyl s b)-p‖≤(C*L+(C*R)/σ)*Real.exp ((-σ)*s)) ∧
      ∀V:Set SpaceModel,V∈𝓝 p→∃S≥s₀,∀s≥S,∀b,Y (cyl s b)∈V := by
  let g:=fun t=>cyl t a
  let f:=Y ∘ g
  let d:=deriv f
  have P (s:ℝ) (hs:s₀≤s) := actual_recovery_true_native_path_speed_through_any_physical_development
    A N Y reg g s R R0 (np _).le (ray s hs)
  apply actual_recovery_same_inner_end_uniform_point Y cyl a d s₀ (C*R) (C*L) σ (mul_nonneg C0 R0) (mul_nonneg C0 L0) sp
  · intro s hs
    have cs : ContDiffAt ℝ 2 f s := (P s hs).1
    change ContinuousWithinAt (fun t=>(fderiv ℝ f t) (1:ℝ)) (Ici s₀) s
    exact (((cs.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
  · intro s hs
    exact ((P s hs).1.differentiableAt (by norm_num)).hasDerivAt
  · intro s hs
    exact (P s hs).2.trans ((mul_le_mul_of_nonneg_right (lapse s hs a) R0).trans_eq (by ring))
  · intro s hs b
    obtain ⟨c,first,last,paths⟩:=arcs s hs b
    apply actual_recovery_exp_paths_transverse Y cyl s ((C*L)*Real.exp ((-σ)*s)) a b c (deriv (Y ∘ c)) first last
    · intro t ht
      exact ((actual_recovery_true_native_path_speed_through_any_physical_development A N Y reg c t L L0 (np _).le (paths t ht).2).1.differentiableAt (by norm_num)).hasDerivAt
    · intro t ht
      obtain ⟨z,hz⟩:=(paths t ht).1
      have bd:=(actual_recovery_true_native_path_speed_through_any_physical_development A N Y reg c t L L0 (np _).le (paths t ht).2).2
      rw [hz] at bd
      exact bd.trans ((mul_le_mul_of_nonneg_right (lapse s hs z) L0).trans_eq (by ring))

#print axioms actual_recovery_true_native_path_speed_through_any_physical_development
#print axioms actual_recovery_original_cylinder_metric_delivers_same_uniform_point
end
end EMClassification.Tod3.Recovery