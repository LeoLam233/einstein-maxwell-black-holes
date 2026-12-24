import TOD2_WEDGE_ORIGINAL_ACTUAL_TWO_AXIS_GRAPHS_R2

/-! C30R L1866–1873: in the same normal plane the two axes of the
closed exterior quadrant cut out two implicit smooth graphs.
Their maximum is the actual visible edge. The full interval between
the axes is not replaced by a single presumed differentiable edge. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem other_end_actual_axis_hit_is_C2
    (d:Y×ℝ→ℝ) (p:Y) (z:ℝ) (h:d (p,z)=0)
    (dC:ContDiffAt ℝ (1+1) d (p,z))
    (transverse:fderiv ℝ d (p,z) (0,1)≠0) :
    ∃ a:Y→ℝ,a p=z ∧ ContDiffAt ℝ (1+1) a p ∧ ∀ᶠ y in 𝓝 p,d (y,a y)=0 := by
  let q : Y×ℝ := (p,z)
  let c : ℝ := fderiv ℝ d q (0,1)
  have c0 : c≠0 := transverse
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  let J : ℝ→L[ℝ]ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let E : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse L J
    (fun x=>by change c⁻¹*(c*x)=x;field_simp)
    (fun x=>by change c*(c⁻¹*x)=x;field_simp)
  have V : (fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)=L := by
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ d q (0,t)=c*t
    rw [show ((0,t):Y×ℝ)= t • ((0,1):Y×ℝ) by simp,map_smul,smul_eq_mul]
    exact mul_comm _ _
  have inv : ((fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)).IsInvertible := by
    rw [V]
    exact ⟨E,rfl⟩
  have reg : ContDiffAt ℝ (1+1) d q := dC
  let B := reg.implicitFunction (by decide) inv
  have BC : ContDiffAt ℝ (1+1) B p := reg.contDiffAt_implicitFunction _ _
  have eq : ∀ᶠ w in 𝓝 q,d w=d q ↔ B w.1=w.2 :=
    reg.eventually_apply_eq_iff_implicitFunction _ _
  have B0 : B p=z := eq.self_of_nhds.mp rfl
  have path : ContinuousAt (fun y=>(y,B y)) p := continuousAt_id.prodMk BC.continuousAt
  have near : Filter.Tendsto (fun y=>(y,B y)) (𝓝 p) (𝓝 q) := by simpa only [B0] using path.tendsto
  refine ⟨B,B0,BC,?_⟩
  filter_upwards [near.eventually eq] with y hy
  exact (hy.mpr rfl).trans h

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.other_end_actual_axis_hit_is_C2
