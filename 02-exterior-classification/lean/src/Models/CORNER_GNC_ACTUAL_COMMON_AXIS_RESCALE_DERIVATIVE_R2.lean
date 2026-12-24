import TOD2_CORNER_GNC_ACTUAL_EXP_TRANSITION_SAME_SCREEN_FORMULA_R4

/-! Differentiating the shared actual affine axis and its real
label-dependent rescaling gives the two cut tangent directions.
The maps are identified only on the shared B=0 face; no ambient
transition or transverse derivative is assumed here. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def gncActualRescaledCutDerivative (c:E→ℝ) (x w:E) : E :=
  ((axisRead 0 w*c x-axisRead 0 x*fderiv ℝ c x w)/(c x)^2) • eAxis 0+
    axisRead 2 w • eAxis 2+axisRead 3 w • eAxis 3

theorem gnc_actual_affine_axis_rescaling_reads_same_cut_tangents
    (c:E→ℝ) (x w:E) (c0:c x≠0) (C:DifferentiableAt ℝ c x) :
    let F:=gncActualVertexTransitionBase (fun x=>(c x)⁻¹)
    HasDerivAt (fun t:ℝ=>F (x+t • w)) (gncActualRescaledCutDerivative c x w) 0 := by
  intro F
  let z:=fun t:ℝ=>x+t • w
  have z0 : z 0=x := by simp [z]
  have Z : HasDerivAt z w 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have L (i:Ix4) : HasDerivAt (fun t=>axisRead i (z t)) (axisRead i w) 0 :=
    (axisRead i).hasFDerivAt.comp_hasDerivAt 0 Z
  have C₁ : HasDerivAt (fun t=>c (z t)) (fderiv ℝ c x w) 0 :=
    C.hasFDerivAt.comp_hasDerivAt_of_eq 0 Z z0.symm
  have A₁ : HasDerivAt (fun t=>axisRead 0 (z t)/c (z t))
      ((axisRead 0 w*c x-axisRead 0 x*fderiv ℝ c x w)/(c x)^2) 0 := by
    have H := (L 0).div C₁ (by rwa [z0])
    rwa [z0] at H
  have A₂ := ((A₁.smul_const (eAxis 0)).add ((L 2).smul_const (eAxis 2))).add
    ((L 3).smul_const (eAxis 3))
  have read : (fun t:ℝ=>F (z t))=
      (fun t:ℝ=>(axisRead 0 (z t)/c (z t)) • eAxis 0+axisRead 2 (z t) • eAxis 2+axisRead 3 (z t) • eAxis 3) := by
    funext t
    simp only [F,gncActualVertexTransitionBase,smul_smul,div_eq_mul_inv]
  rw [read]
  unfold gncActualRescaledCutDerivative
  exact A₂.congr_of_eventuallyEq (Eventually.of_forall (fun _=>rfl))

theorem gnc_actual_true_shared_axis_germ_pays_physical_tangent_chain
    (c:E→ℝ) (old new:E→E) (x w:E) (c0:c x≠0) (C:DifferentiableAt ℝ c x)
    (x0:axisRead 1 x=0) (w0:axisRead 1 w=0) :
    let F:=gncActualVertexTransitionBase (fun x=>(c x)⁻¹)
    DifferentiableAt ℝ old (F x)→DifferentiableAt ℝ new x→
    (∀ᶠ z in 𝓝 x,axisRead 1 z=0→new z=old (F z)) →
    new x=old (F x)∧fderiv ℝ new x w=fderiv ℝ old (F x) (gncActualRescaledCutDerivative c x w) := by
  intro F oldD newD shared
  let z:=fun t:ℝ=>x+t • w
  have z0 : z 0=x := by simp [z]
  have Z : HasDerivAt z w 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have zB (t:ℝ) : axisRead 1 (z t)=0 := by
    unfold z
    rw [map_add,map_smul,x0,w0,smul_zero,add_zero]
  have A : HasDerivAt (fun t=>new (z t)) (fderiv ℝ new x w) 0 :=
    newD.hasFDerivAt.comp_hasDerivAt_of_eq 0 Z z0.symm
  have FC := gnc_actual_affine_axis_rescaling_reads_same_cut_tangents c x w c0 C
  have B : HasDerivAt (fun t=>old (F (z t)))
      (fderiv ℝ old (F x) (gncActualRescaledCutDerivative c x w)) 0 :=
    oldD.hasFDerivAt.comp_hasDerivAt_of_eq 0 FC (congrArg F z0.symm)
  have H : Tendsto z (𝓝 0) (𝓝 x) := z0 ▸ Z.continuousAt
  have EQ : (fun t=>new (z t))=ᶠ[𝓝 0](fun t=>old (F (z t))) :=
    (H.eventually shared).mono fun t ht=>ht (zB t)
  exact ⟨shared.self_of_nhds x0,A.unique (B.congr_of_eventuallyEq EQ)⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_affine_axis_rescaling_reads_same_cut_tangents
#print axioms EMClassification.WedgeEdge.gnc_actual_true_shared_axis_germ_pays_physical_tangent_chain
