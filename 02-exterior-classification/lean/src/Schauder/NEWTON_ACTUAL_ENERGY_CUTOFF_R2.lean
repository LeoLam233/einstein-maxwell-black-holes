import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2
import TOD6_HORIZON_MOSER_RADIAL_CUTOFF_R2

/-! Smooth fixed spatial cutoff and its actual first and second
rescaled derivatives. This uses the same graph Laplace trace. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_compact_smooth_real_bound
    (u : SpaceModel→ℝ) (hu : Continuous u) (hK : HasCompactSupport u) :
    ∃ C≥0,∀ x,|u x|≤C := by
  let K := insert (0:SpaceModel) (tsupport u)
  have h : IsCompact K := hK.insert _
  obtain ⟨x,hx,hM⟩ := h.exists_isMaxOn (Set.insert_nonempty _ _) hu.abs.continuousOn
  refine ⟨|u x|,abs_nonneg _,fun y=>?_⟩
  by_cases hy : y∈tsupport u
  · exact hM (Set.mem_insert_of_mem _ hy)
  · have hz : u y=0 := by
      by_contra! d
      exact hy (subset_tsupport u (show y∈Function.support u from d))
    rw [hz,abs_zero]
    exact abs_nonneg _

def actualNewtonEnergyCut : SpaceModel→ℝ := horizonMoserRadialCutoff 0 1 2

def actualNewtonEnergyScaledCut (r : ℝ) (x : SpaceModel) : ℝ :=
  actualNewtonEnergyCut (r⁻¹ • x)

theorem actualNewton_energy_fixed_cut :
    ContDiff ℝ ∞ actualNewtonEnergyCut ∧ HasCompactSupport actualNewtonEnergyCut ∧
      tsupport actualNewtonEnergyCut⊆closedBall 0 2 ∧
      (∀ x,0≤actualNewtonEnergyCut x ∧ actualNewtonEnergyCut x≤1) ∧
      ∀ x∈closedBall (0:SpaceModel) 1,actualNewtonEnergyCut x=1 :=
  horizonMoserRadialCutoff_props 0 (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2)

theorem actualNewton_energy_scaled_cut_smooth_and_compact {r : ℝ} (hr : 0<r) :
    ContDiff ℝ ∞ (actualNewtonEnergyScaledCut r) ∧ HasCompactSupport (actualNewtonEnergyScaledCut r) := by
  let L : SpaceModel→L[ℝ]SpaceModel := r⁻¹ • ContinuousLinearMap.id ℝ SpaceModel
  refine ⟨actualNewton_energy_fixed_cut.1.comp L.contDiff,?_⟩
  have F : tsupport (actualNewtonEnergyScaledCut r)⊆closedBall 0 (2*r) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra! hn
    have nn : 2*r<‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hn
    have hI : r⁻¹ • x ∉ closedBall (0:SpaceModel) 2 := by
      simp only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,not_le]
      rw [mul_comm,←div_eq_mul_inv]
      exact (lt_div_iff₀ hr).2 nn
    exact hx (by
      by_contra! nz
      exact hI (actualNewton_energy_fixed_cut.2.2.1
        (subset_tsupport actualNewtonEnergyCut (show r⁻¹ • x∈Function.support actualNewtonEnergyCut from nz))))
  exact (isCompact_closedBall (0:SpaceModel) (2*r)).of_isClosed_subset isClosed_closure F

theorem actualNewton_energy_scaled_direction (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u)
    (r : ℝ) (x e : SpaceModel) :
    graphDir e (fun x=>u (r⁻¹ • x)) x=r⁻¹*graphDir e u (r⁻¹ • x) := by
  let L : SpaceModel→L[ℝ]SpaceModel := r⁻¹ • ContinuousLinearMap.id ℝ SpaceModel
  have D := ((hu.differentiable (by simp) (L x)).hasFDerivAt.comp (g:=u) (f:=L) x L.hasFDerivAt).fderiv
  change fderiv ℝ (fun x=>u (r⁻¹ • x)) x=_ at D
  unfold graphDir
  rw [D]
  simp only [ContinuousLinearMap.comp_apply,L,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem actualNewton_energy_scaled_cut_derivatives (r : ℝ) (x : SpaceModel) (i j : Ix3) :
    graphDir (endUnitAxis i) (actualNewtonEnergyScaledCut r) x=
      r⁻¹*graphDir (endUnitAxis i) actualNewtonEnergyCut (r⁻¹ • x) ∧
      graphCoreHessian (actualNewtonEnergyScaledCut r) x i j=
        (r⁻¹)^2*graphCoreHessian actualNewtonEnergyCut (r⁻¹ • x) i j := by
  have H := actualNewton_energy_fixed_cut.1
  refine ⟨actualNewton_energy_scaled_direction _ H r x (endUnitAxis i),?_⟩
  have E : graphDir (endUnitAxis j) (actualNewtonEnergyScaledCut r)=
      fun y=>r⁻¹*graphDir (endUnitAxis j) actualNewtonEnergyCut (r⁻¹ • y) :=
    funext (fun y=>actualNewton_energy_scaled_direction _ H r y (endUnitAxis j))
  unfold graphCoreHessian
  rw [E]
  have D := actualNewton_energy_scaled_direction (graphDir (endUnitAxis j) actualNewtonEnergyCut)
    (graphDir_smooth actualNewtonEnergyCut (endUnitAxis j) H) r x (endUnitAxis i)
  unfold graphDir at D ⊢
  rw [fderiv_const_mul]
  · simp only [smul_apply,smul_eq_mul]
    rw [D]
    ring
  · exact ((graphDir_smooth _ _ H).differentiable (by simp)).differentiableAt.comp x
      ((r⁻¹ • ContinuousLinearMap.id ℝ SpaceModel :
        SpaceModel→L[ℝ]SpaceModel).differentiableAt)

theorem actualNewton_energy_real_product_Hessian
    (u v : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (x : SpaceModel) (i j : Ix3) :
    graphCoreHessian (fun y=>u y*v y) x i j=
      u x*graphCoreHessian v x i j+v x*graphCoreHessian u x i j+
        graphDir (endUnitAxis i) u x*graphDir (endUnitAxis j) v x+
        graphDir (endUnitAxis i) v x*graphDir (endUnitAxis j) u x := by
  have prod (f g : SpaceModel→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (e y : SpaceModel) :
      graphDir e (fun y=>f y*g y) y=f y*graphDir e g y+g y*graphDir e f y := by
    unfold graphDir
    change fderiv ℝ (f*g) y e=_
    rw [((hf.differentiable (by simp) y).hasFDerivAt.mul
      (hg.differentiable (by simp) y).hasFDerivAt).fderiv]
    simp only [smul_apply,add_apply,smul_eq_mul]
  have E : graphDir (endUnitAxis j) (fun y=>u y*v y)=
      fun y=>u y*graphDir (endUnitAxis j) v y+v y*graphDir (endUnitAxis j) u y :=
    funext (prod u v hu hv (endUnitAxis j))
  let f := fun y=>u y*graphDir (endUnitAxis j) v y
  let g := fun y=>v y*graphDir (endUnitAxis j) u y
  have hf : ContDiff ℝ ∞ f := hu.mul (graphDir_smooth _ _ hv)
  have hg : ContDiff ℝ ∞ g := hv.mul (graphDir_smooth _ _ hu)
  have add : graphDir (endUnitAxis i) (fun y=>f y+g y) x=
      graphDir (endUnitAxis i) f x+graphDir (endUnitAxis i) g x := by
    unfold graphDir
    change fderiv ℝ (f+g) x (endUnitAxis i)=_
    rw [((hf.differentiable (by simp) x).hasFDerivAt.add
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  unfold graphCoreHessian
  rw [E,add]
  change graphDir (endUnitAxis i) (fun y=>u y*graphDir (endUnitAxis j) v y) x+
    graphDir (endUnitAxis i) (fun y=>v y*graphDir (endUnitAxis j) u y) x=_
  rw [prod u _ hu (graphDir_smooth _ _ hv),prod v _ hv (graphDir_smooth _ _ hu)]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_compact_smooth_real_bound
#print axioms EMClassification.Tod4.actualNewton_energy_fixed_cut
#print axioms EMClassification.Tod4.actualNewton_energy_scaled_cut_smooth_and_compact
#print axioms EMClassification.Tod4.actualNewton_energy_scaled_direction
#print axioms EMClassification.Tod4.actualNewton_energy_scaled_cut_derivatives
#print axioms EMClassification.Tod4.actualNewton_energy_real_product_Hessian