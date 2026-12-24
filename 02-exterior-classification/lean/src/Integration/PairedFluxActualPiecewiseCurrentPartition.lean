import integration_tod3.PairedFluxActualPartitionToStokes

/-! On the genuine doubled open manifold the scalar density and
current need not be continuous across the seam. The test-partition
derivative nevertheless cancels pointwise using the same current
read in the same atlas chart; this requires no derivative of the
piecewise coefficients themselves. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualPiecewiseSwitchedWeightedAt
    (d : M→ℝ) (j : M→SpaceModel) (χ : M→ℝ) (x : M) : ℝ :=
  χ x*d x+(fderiv ℝ (χ ∘ (A.chart x).symm) (A.chart x x)) (j x)

theorem actual_piecewise_physical_test_partition_same_current
    {I : Type*} (P : Finset I) (d : M→ℝ) (j : M→SpaceModel)
    (χ : I→M→ℝ) (test : M→ℝ) (x : M)
    (cd : ∀ i∈P,DifferentiableAt ℝ (χ i ∘ (A.chart x).symm) (A.chart x x))
    (part : (fun y=>∑ i∈P,χ i y)=ᶠ[𝓝 x] test) :
    (∑ i∈P,actualPiecewiseSwitchedWeightedAt (A:=A) d j (χ i) x)=
      actualPiecewiseSwitchedWeightedAt (A:=A) d j test x := by
  let c := A.chart x
  let y := c x
  have pos := c.map_source (A.memSource x)
  have xy : c.symm y=x := c.left_inv (A.memSource x)
  have R : Tendsto c.symm (𝓝 y) (𝓝 x) :=
    xy ▸ (c.symm.continuousOn.continuousAt (c.open_target.mem_nhds pos)).tendsto
  let φ := fun i=>χ i ∘ c.symm
  have Q : (fun u=>∑ i∈P,φ i u)=ᶠ[𝓝 y] test ∘ c.symm := part.comp_tendsto R
  have der := Q.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_fun_sum cd] at der
  have coef := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (j x)) der
  simp only [sum_apply] at coef
  unfold actualPiecewiseSwitchedWeightedAt
  change (∑ i∈P,(χ i x*d x+fderiv ℝ (φ i) y (j x)))=test x*d x+fderiv ℝ (test ∘ c.symm) y (j x)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,part.eq_of_nhds,coef]

theorem actual_piecewise_physical_cutoff_current_zero_off_support
    (d : M→ℝ) (j : M→SpaceModel) (χ : M→ℝ) {x : M} (off : x∉tsupport χ) :
    actualPiecewiseSwitchedWeightedAt (A:=A) d j χ x=0 := by
  let c := A.chart x
  let y := c x
  have V : χ=ᶠ[𝓝 x](fun _=>0) :=
    (isClosed_tsupport χ).isOpen_compl.eventually_mem off |>.mono
      (fun _ hy=>image_eq_zero_of_notMem_tsupport hy)
  have h : y∈c.target := c.map_source (A.memSource x)
  have R : Tendsto c.symm (𝓝 y) (𝓝 x) :=
    (c.left_inv (A.memSource x)) ▸ (c.symm.continuousOn.continuousAt (c.open_target.mem_nhds h)).tendsto
  have Z : χ ∘ c.symm=ᶠ[𝓝 y](fun _=>(0:ℝ)) := V.comp_tendsto R
  unfold actualPiecewiseSwitchedWeightedAt
  rw [V.eq_of_nhds,zero_mul,zero_add,Z.fderiv_eq,(hasFDerivAt_const (0:ℝ) y).fderiv,zero_apply]

#print axioms actual_piecewise_physical_test_partition_same_current
#print axioms actual_piecewise_physical_cutoff_current_zero_off_support
end
end EMClassification.Tod3.SwitchedFlux