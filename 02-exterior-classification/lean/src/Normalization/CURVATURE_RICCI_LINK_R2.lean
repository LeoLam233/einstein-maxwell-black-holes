import TOD2_NORM_KILLING_COMM_R4

/-! The curvature in the written Killing transport has the exact
coordinate trace of the original physical Einstein equation. The
order of the derivative Christoffel slots is justified by actual
torsion symmetry on the same chart, not an assumed trace theorem. -/
namespace EMClassification
open Set Function Filter
open scoped ContDiff Topology Manifold BigOperators
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel

theorem norm_chartGamma_axes (G : Cov2) (x : E) (k i j : Ix4) :
    chartGamma G x (eAxis i) (eAxis j) k=christoffel G x k i j := by
  rw [chartGamma_coord]
  have basisDelta (a b : Ix4) : eAxis a b=(if b=a then 1 else 0) := rfl
  simp [basisDelta,mul_ite]

theorem norm_chartGamma_firstAxis (G : Cov2) (x : E) (k i : Ix4) (v : E) :
    chartGamma G x (eAxis i) v k=∑j,christoffel G x k i j*v j := by
  rw [chartGamma_coord]
  have basisDelta (a b : Ix4) : eAxis a b=(if b=a then 1 else 0) := rfl
  simp [basisDelta,mul_ite]

theorem norm_chartGamma_partial (G : Cov2) (x : E) (hG : DifferentiableAt ℝ (chartGamma G) x)
    (k a i j : Ix4) :
    fderiv ℝ (chartGamma G) x (eAxis a) (eAxis i) (eAxis j) k=
      chartPartial (fun y=>christoffel G y k i j) x a := by
  let r := normChartLine x (eAxis a)
  have P := ((norm_chart_line_differentiates (chartGamma G) (eAxis a) hG).clm_apply
    (hasDerivAt_const (0:ℝ) (eAxis i))).clm_apply (hasDerivAt_const (0:ℝ) (eAxis j))
  simp only [map_zero,add_zero] at P
  have Q := (axisRead k).hasFDerivAt.comp_hasDerivAt 0 P
  have eq : (fun y=>christoffel G y k i j) =
      (fun y=>axisRead k (chartGamma G y (eAxis i) (eAxis j))) :=
    funext (fun y=>(norm_chartGamma_axes G y k i j).symm)
  have D : DifferentiableAt ℝ (fun y=>christoffel G y k i j) x := by
    rw [eq]
    exact (axisRead k).differentiableAt.comp x
      ((hG.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
  have R := norm_chart_line_differentiates _ (eAxis a) D
  rw [eq] at R
  have Q' : HasDerivAt
      ((fun y=>axisRead k (chartGamma G y (eAxis i) (eAxis j))) ∘ normChartLine x (eAxis a))
      (fderiv ℝ (chartGamma G) x (eAxis a) (eAxis i) (eAxis j) k) 0 := Q
  rw [chartPartial,eq]
  exact Q'.unique R

theorem norm_written_christoffel_symm_near (G : Cov2) (x : E)
    (ht : ∀ᶠ y in 𝓝 x,∀ u v,chartGamma G y u v=chartGamma G y v u)
    (k i j : Ix4) :
    (fun y=>christoffel G y k i j)=ᶠ[𝓝 x] (fun y=>christoffel G y k j i) := by
  filter_upwards [ht] with y h
  rw [←norm_chartGamma_axes,←norm_chartGamma_axes,h]

theorem norm_actual_killing_curvature_reads_physical_ricci (G : Cov2) (x : E)
    (hG : DifferentiableAt ℝ (chartGamma G) x)
    (ht : ∀ᶠ y in 𝓝 x,∀ u v,chartGamma G y u v=chartGamma G y v u) (i j : Ix4) :
    ∑k,normChartCurvature G x (eAxis k) (eAxis j) (eAxis i) k=ricci G x i j := by
  unfold ricci
  apply Finset.sum_congr rfl
  intro k _
  have T (a b c : Ix4) : christoffel G x a b c=christoffel G x a c b :=
    (norm_written_christoffel_symm_near G x ht a b c).eq_of_nhds
  have dT (k a b c : Ix4) :
      chartPartial (fun y=>christoffel G y k a b) x c=
      chartPartial (fun y=>christoffel G y k b a) x c :=
    congrArg (fun X : E→L[ℝ]ℝ=>X (eAxis c))
      (norm_written_christoffel_symm_near G x ht k a b).fderiv_eq
  simp only [normChartCurvature,PiLp.add_apply,PiLp.sub_apply,norm_chartGamma_partial G x hG]
  rw [dT k j i k,dT k k i j,norm_chartGamma_firstAxis,norm_chartGamma_firstAxis]
  simp_rw [norm_chartGamma_axes,T _ j i,T _ k i,Finset.sum_sub_distrib]
  ring

end
end EMClassification
#print axioms EMClassification.norm_chartGamma_partial
#print axioms EMClassification.norm_actual_killing_curvature_reads_physical_ricci
