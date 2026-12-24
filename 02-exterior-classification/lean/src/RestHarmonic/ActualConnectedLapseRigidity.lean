import integration_tod3.RestActualSpatialGlobalCompactStokes
import integration_tod3.RestActualLapseMassSmoothExhaustion

/-! A connected physical maximal section cannot carry zero lapse
gradient while its same outer and inner lapse limits differ.
The passage from pointwise zero gradient to a single constant
uses real open spatial charts and the original topology. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_zero_chart_gradient_makes_global_lapse_constant
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    (A : ActualSpatialMetricAtlas M) (N : M→ℝ)
    (Ns : restActualSpatialWrittenSmooth A N)
    (zero : ∀ p z,z∈(A.chart p).target→normCutSpatialPartial (N ∘ (A.chart p).symm) z=0)
    (x : M) : ∀ y,N y=N x := by
  have near_const (p : M) : N=ᶠ[𝓝 p](fun _=>N p) := by
    let e := A.chart p
    let z := e p
    let u := N ∘ e.symm
    have hp := A.memSource p
    have zT := e.map_source hp
    obtain ⟨r,r0,R⟩ := Metric.isOpen_iff.mp e.open_target z zT
    have D (y : SpaceModel) (hy : y∈Metric.ball z r) :
        HasFDerivAt u (0:SpaceModel→L[ℝ]ℝ) y := by
      have P : y∈e.target := R hy
      have Du := (((Ns p) y P).contDiffAt (e.open_target.mem_nhds P)).differentiableAt (by simp)
      have E : fderiv ℝ u y=0 := by
        ext v
        have H (i : Ix3) : (fderiv ℝ u y) (endUnitAxis i)=0 :=
          congrFun (zero p y P) i
        conv_lhs => rw [←sum_smul_endUnitAxis v]
        simp only [map_sum,map_smul,smul_eq_mul,H,mul_zero,Finset.sum_const_zero,zero_apply]
      exact E ▸ Du.hasFDerivAt
    have hbound (w : SpaceModel) (hw : w∈Metric.ball z r) :
        ‖fderiv ℝ u w-(0:SpaceModel→L[ℝ]ℝ)‖≤0 := by
      rw [(D w hw).fderiv,sub_zero,norm_zero]
    have hsame (w : SpaceModel) (hw : w∈Metric.ball z r) : u w=u z := by
      have P := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le'
        (fun y hy=>(D y hy).differentiableAt) hbound (Metric.mem_ball_self r0) hw
      have Q : ‖u w-u z‖≤0 := by simpa using P
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Q (norm_nonneg _)))
    have EC : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds hp)
    filter_upwards [e.open_source.mem_nhds hp,EC.eventually (Metric.ball_mem_nhds z r0)] with y hy he
    have E := hsame (e y) he
    change N (e.symm (e y))=N (e.symm (e p)) at E
    rwa [e.left_inv hy,e.left_inv hp] at E
  let V : Set M := {y | N y=N x}
  have VO : IsOpen V := isOpen_iff_mem_nhds.mpr (fun z hz=>by
    filter_upwards [near_const z] with y hy
    exact hy.trans hz)
  have VC : IsOpen Vᶜ := isOpen_iff_mem_nhds.mpr (fun z hz=>by
    filter_upwards [near_const z] with y hy
    intro h
    exact hz (hy.symm.trans h))
  have W : V=univ := (show IsClopen V from ⟨isOpen_compl_iff.mp VC,VO⟩).eq_univ ⟨x,rfl⟩
  intro y
  have hh : y∈V := W.symm ▸ mem_univ y
  exact hh

theorem rest_mass_actual_unequal_inner_outer_lapse_limits_force_nonzero_gradient
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    (A : ActualSpatialMetricAtlas M) (N : M→ℝ)
    (Ns : restActualSpatialWrittenSmooth A N)
    (outer inner : ℕ→M)
    (Lout : Tendsto (fun n=>N (outer n)) atTop (𝓝 1))
    (Lin : Tendsto (fun n=>N (inner n)) atTop (𝓝 0)) :
    ∃ p z,z∈(A.chart p).target ∧ normCutSpatialPartial (N ∘ (A.chart p).symm) z≠0 := by
  by_contra! H
  have EQ := rest_mass_actual_zero_chart_gradient_makes_global_lapse_constant A N Ns H (outer 0)
  have O : Tendsto (fun _ : ℕ=>N (outer 0)) atTop (𝓝 1) := Lout.congr (fun n=>EQ (outer n))
  have I : Tendsto (fun _ : ℕ=>N (outer 0)) atTop (𝓝 0) := Lin.congr (fun n=>EQ (inner n))
  exact one_ne_zero (tendsto_nhds_unique O I)

theorem rest_mass_actual_lapse_zero_gradient_and_same_outer_limit
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    (A : ActualSpatialMetricAtlas M) (N : M→ℝ)
    (Ns : restActualSpatialWrittenSmooth A N)
    (zero : ∀ p z,z∈(A.chart p).target→normCutSpatialPartial (N ∘ (A.chart p).symm) z=0)
    (outer : ℕ→M) (Lout : Tendsto (fun n=>N (outer n)) atTop (𝓝 1)) :
    ∀ x,N x=1 := by
  intro x
  have EQ := rest_mass_actual_zero_chart_gradient_makes_global_lapse_constant A N Ns zero x
  exact (tendsto_nhds_unique (Lout.congr (fun n=>EQ (outer n))) tendsto_const_nhds).symm

#print axioms rest_mass_actual_zero_chart_gradient_makes_global_lapse_constant
#print axioms rest_mass_actual_unequal_inner_outer_lapse_limits_force_nonzero_gradient
#print axioms rest_mass_actual_lapse_zero_gradient_and_same_outer_limit
end
end EMClassification.Tod3.RestHarmonic
