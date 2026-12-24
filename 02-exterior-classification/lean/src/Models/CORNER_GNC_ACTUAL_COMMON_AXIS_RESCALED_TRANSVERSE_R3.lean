import TOD2_CORNER_GNC_ACTUAL_QUADRANT_FIELD_CHANGE_R2

/-! C30R §4 genuinely unique transverse velocity on the shared real
axis of two future completed charts. This is the finite y-dependent
affine rescaling, not a linearized return at the vertex. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gncCommonAxisMetric (γ:E→L[ℝ] E→L[ℝ] ℝ) (x y:GNCVector E) : ℝ :=
  gncQuadrantMetricValue 0 0 (fun _=>0) (fun v w=>γ v w) x y

def gncCommonAxisScaleTangent (A c:ℝ) (dc:E→L[ℝ]ℝ) (z:E) : GNCVector E :=
  ((-A*dc z/c,0),z)

def gncCommonAxisScaledGenerator (c:ℝ) : GNCVector E := ((1/c,0),0)

def gncCommonAxisActualRescaledTransverse (γ:E→L[ℝ] E→L[ℝ] ℝ)
    (A c:ℝ) (dcGradient:E) : GNCVector E :=
  ((-A^2/(4*c)*γ dcGradient dcGradient,c),(A/2) • dcGradient)

theorem gnc_actual_common_axis_scaled_transverse_defining_conditions
    (γ:E→L[ℝ] E→L[ℝ] ℝ) (A c:ℝ) (c0:0<c) (dc:E→L[ℝ]ℝ) (v:E)
    (grad:∀z,γ v z=dc z) :
    let W:=gncCommonAxisActualRescaledTransverse γ A c v
    gncCommonAxisMetric γ W (gncCommonAxisScaledGenerator c)=1/2 ∧
    (∀z:E,gncCommonAxisMetric γ W (gncCommonAxisScaleTangent A c dc z)=0) ∧
    gncCommonAxisMetric γ W W=0 := by
  intro W
  have n (u w:GNCVector E) : gncCommonAxisMetric γ u w=
      (u.1.1*w.1.2+w.1.1*u.1.2)/2+γ u.2 w.2 := by
    unfold gncCommonAxisMetric gncQuadrantMetricValue
    ring
  refine ⟨?_,?_,?_⟩
  · rw [n]
    dsimp only [W,gncCommonAxisActualRescaledTransverse,gncCommonAxisScaledGenerator]
    rw [map_zero]
    field_simp [c0.ne']
    ring
  · intro z
    rw [n]
    dsimp only [W,gncCommonAxisActualRescaledTransverse,gncCommonAxisScaleTangent]
    simp only [map_smul,smul_apply,smul_eq_mul,grad,mul_zero,zero_add]
    field_simp [c0.ne']
    ring
  · rw [n]
    dsimp only [W,gncCommonAxisActualRescaledTransverse]
    simp only [map_smul,smul_apply,smul_eq_mul]
    field_simp [c0.ne']
    ring

theorem gnc_actual_common_axis_scaled_transverse_unique
    (γ:E→L[ℝ] E→L[ℝ] ℝ) (A c:ℝ) (c0:0<c) (dc:E→L[ℝ]ℝ) (v:E)
    (grad:∀z,γ v z=dc z) (positive:∀z:E,z≠0→0<γ z z)
    (W:GNCVector E) (cross:gncCommonAxisMetric γ W (gncCommonAxisScaledGenerator c)=1/2)
    (cuts:∀z:E,gncCommonAxisMetric γ W (gncCommonAxisScaleTangent A c dc z)=0)
    (nul:gncCommonAxisMetric γ W W=0) :
    W=gncCommonAxisActualRescaledTransverse γ A c v := by
  have n (u w:GNCVector E) : gncCommonAxisMetric γ u w=
      (u.1.1*w.1.2+w.1.1*u.1.2)/2+γ u.2 w.2 := by
    unfold gncCommonAxisMetric gncQuadrantMetricValue
    ring
  have B : W.1.2=c := by
    rw [n] at cross
    dsimp only [gncCommonAxisScaledGenerator] at cross
    simp only [mul_zero,zero_add,map_zero,add_zero] at cross
    field_simp [c0.ne'] at cross
    linarith only [cross]
  have X : W.2=(A/2) • v := by
    let d:=W.2-(A/2) • v
    have E (z:E) : γ d z=0 := by
      have P := cuts z
      rw [n] at P
      dsimp only [gncCommonAxisScaleTangent] at P
      rw [B] at P
      unfold d
      rw [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,grad]
      field_simp [c0.ne'] at P ⊢
      linarith only [P]
    by_contra! Z
    exact (positive d (sub_ne_zero.mpr Z)).ne' (E d)
  have A' : W.1.1=-A^2/(4*c)*γ v v := by
    rw [n,B,X] at nul
    simp only [map_smul,smul_apply,smul_eq_mul] at nul
    have Q : -A^2/(4*c)*γ v v=(-A^2/4*γ v v)/c := by
      field_simp [c0.ne']
    rw [Q]
    apply (eq_div_iff c0.ne').2
    nlinarith only [nul]
  exact Prod.ext (Prod.ext A' B) X

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_common_axis_scaled_transverse_defining_conditions
#print axioms EMClassification.WedgeEdge.gnc_actual_common_axis_scaled_transverse_unique
