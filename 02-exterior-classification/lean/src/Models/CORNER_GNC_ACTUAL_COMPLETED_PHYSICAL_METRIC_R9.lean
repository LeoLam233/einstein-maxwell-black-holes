import TOD2_CORNER_GNC_ACTUAL_COMPLETED_QUADRANT_BOOST_PERIOD_R10

/-! The completed quadratic metric is assembled from the actual
periodic fields, with no insertion of an unrelated extension near the
axes. Metric identities are for arbitrary two written velocities. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "A" => (Fin 2→ℝ)
local notation "Y" => (GNCVector (Fin 2→ℝ))

def gncActualCompletedMetricValue
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (z:SpaceTimeModel) (u w:Y) : ℝ :=
  gncQuadrantMetricValue (axisRead 1 z) (gncActualCompletedCornerCoefficient κ P f z)
    (fun v:A=>∑i:Fin 2,gncActualCompletedCornerCoefficient κ P (h i) z*v i)
    (fun v w:A=>∑i:Fin 2,∑j:Fin 2,gncActualCompletedCornerCoefficient κ P (γ i j) z*v i*w j)
    u w

theorem gnc_actual_completed_metric_exact_original_on_open_quadrant
    (κ P:ℝ) (κ0:κ≠0) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (z:SpaceTimeModel) (u w:Y)
    (A0:0<z 0) (B0:0<z 1) :
    let x:=gncActualLogQuadrant κ z
    let r:=κ*z 0*z 1/2
    gncActualCompletedMetricValue κ P f h γ z u w =
      gncActualMetricValue r (-2*κ+r*f x) (fun v:A=>∑i:Fin 2,h i x*v i)
        (fun v w:A=>∑i:Fin 2,∑j:Fin 2,γ i j x*v i*w j)
        (quadrantToGNCVector κ (z 0) (z 1) u) (quadrantToGNCVector κ (z 0) (z 1) w) := by
  intro x r
  have E (f:SpaceTimeModel→ℝ) : gncActualCompletedCornerCoefficient κ P f z=f x := by
    unfold gncActualCompletedCornerCoefficient gncActualZeroOutsideOpenQuadrant
    rw [ite_eq_left ⟨A0,B0⟩,←gnc_actual_mean_erases_the_exact_log_pole κ z]
    simp only [Function.comp_apply]
    change gncActualMeanOnOriginalTimeZero P f x+(f x-gncActualMeanOnOriginalTimeZero P f x)=f x
    ring
  unfold gncActualCompletedMetricValue
  simp only [E]
  exact (gnc_actual_quadrant_metric_pull_exact κ (z 0) (z 1) (f x) κ0 A0.ne' _ _ u w).symm

theorem gnc_actual_completed_metric_is_smooth_on_same_corner
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (V:Set SpaceTimeModel)
    (F:ContDiffOn ℝ ∞ (gncActualCompletedCornerCoefficient κ P f) V)
    (H:∀i,ContDiffOn ℝ ∞ (gncActualCompletedCornerCoefficient κ P (h i)) V)
    (G:∀i j,ContDiffOn ℝ ∞ (gncActualCompletedCornerCoefficient κ P (γ i j)) V) (u w:Y) :
    ContDiffOn ℝ ∞ (fun z=>gncActualCompletedMetricValue κ P f h γ z u w) V := by
  let B:=axisRead 1
  have D (v:A) : ContDiffOn ℝ ∞ (fun z=>∑i:Fin 2,
      gncActualCompletedCornerCoefficient κ P (h i) z*v i) V :=
    ContDiffOn.sum (fun i _=>(H i).mul contDiffOn_const)
  have E : ContDiffOn ℝ ∞ (fun z=>∑i:Fin 2,∑j:Fin 2,
      gncActualCompletedCornerCoefficient κ P (γ i j) z*u.2 i*w.2 j) V :=
    ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>((G i j).mul contDiffOn_const).mul contDiffOn_const))
  have P₁ : ContDiffOn ℝ ∞ (fun z=>B z^2*gncActualCompletedCornerCoefficient κ P f z/4*u.1.1*w.1.1) V :=
    (((B.contDiff.contDiffOn.pow 2).mul F).div_const 4).mul contDiffOn_const |>.mul contDiffOn_const
  have P₂ : ContDiffOn ℝ ∞ (fun z=>B z/2*(u.1.1*(∑i:Fin 2,
      gncActualCompletedCornerCoefficient κ P (h i) z*w.2 i)+w.1.1*(∑i:Fin 2,
      gncActualCompletedCornerCoefficient κ P (h i) z*u.2 i))) V :=
    (B.contDiff.contDiffOn.div_const 2).mul ((contDiffOn_const.mul (D w.2)).add (contDiffOn_const.mul (D u.2)))
  unfold gncActualCompletedMetricValue gncQuadrantMetricValue
  exact ((contDiffOn_const.add P₁).add P₂).add E

theorem gnc_actual_completed_metric_genuine_local_period_isometry
    (κ P:ℝ) (κ0:κ≠0) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (O:Set SpaceTimeModel)
    (F:∀x∈O,f (x+P • eAxis 0)=f x) (H:∀i,∀x∈O,h i (x+P • eAxis 0)=h i x)
    (G:∀i j,∀x∈O,γ i j (x+P • eAxis 0)=γ i j x)
    (z:SpaceTimeModel) (u w:Y) (Room:0<z 0→0<z 1→gncActualLogQuadrant κ z∈O) :
    let a:=Real.exp (κ*P)
    gncActualCompletedMetricValue κ P f h γ (gncActualFourQuadrantBoost a z)
      (gncQuadrantBoostVelocity a u) (gncQuadrantBoostVelocity a w)=
        gncActualCompletedMetricValue κ P f h γ z u w := by
  intro a
  have a0 : a≠0 := (Real.exp_pos _).ne'
  have E (g:SpaceTimeModel→ℝ) (per:∀x∈O,g (x+P • eAxis 0)=g x) :
      gncActualCompletedCornerCoefficient κ P g (gncActualFourQuadrantBoost a z)=
        gncActualCompletedCornerCoefficient κ P g z :=
    gnc_actual_completed_periodic_coefficient_same_positive_boost κ P κ0 O g per z Room
  have H' (i:Fin 2) := E (h i) (H i)
  have G' (i j:Fin 2) := E (γ i j) (G i j)
  unfold gncActualCompletedMetricValue
  rw [(gnc_actual_four_quadrant_boost_reads_all_coordinates a z).2.1,E f F]
  simp only [H',G']
  exact gnc_artificial_original_boost_preserves_pulled_metric a _ _ a0 _ _ u w

theorem gnc_actual_completed_metric_has_exact_non_degenerate_null_angular_block
    (B f:ℝ) (h:A→ℝ) (γ:A→A→ℝ)
    (h0:h 0=0) (g0:∀w,γ 0 w=0) (g1:∀v,γ v 0=0) (G:∀v:A,v≠0→0<γ v v)
    (u:Y) (N:∀w:Y,gncQuadrantMetricValue B f h γ u w=0) : u=0 := by
  obtain ⟨⟨a,b⟩,v⟩ := u
  have A0 := N ((0,1),0)
  simp [gncQuadrantMetricValue,h0,g1] at A0
  have a0 : a=0 := by linarith
  have P := N ((0,0),v)
  rw [show a=0 from a0] at P
  have V : γ v v=0 := by simpa [gncQuadrantMetricValue,h0] using P
  have v0 : v=0 := by
    by_contra! nv
    exact (G v nv).ne' V
  have Q := N ((1,0),0)
  rw [a0,v0] at Q
  have b0 : b=0 := by
    simp [gncQuadrantMetricValue,h0,g0] at Q
    linarith
  simp [a0,b0,v0]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_metric_exact_original_on_open_quadrant
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_metric_is_smooth_on_same_corner
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_metric_genuine_local_period_isometry
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_metric_has_exact_non_degenerate_null_angular_block

