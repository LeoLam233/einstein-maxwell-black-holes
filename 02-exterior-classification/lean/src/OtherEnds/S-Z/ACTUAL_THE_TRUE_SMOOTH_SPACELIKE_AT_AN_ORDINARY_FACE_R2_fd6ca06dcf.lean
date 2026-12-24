import DOC_STATIONARY_CLOCK_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_same_actual_spacelike_finite_section_covector_selects_one_real_tangent_having_positive_physical_pairing_with_both_outgoing_corner_null_axes_without_any_wedge_invariant_section
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (n m:TVec p→L[ℝ] ℝ) (k l:TVec p)
    (kn:H.g p k k=0) (ln:H.g p l l=0) (kp:0<n k) (lp:n l<0)
    (one:m k=0) (two:m l≠0) (sp:∀w:TVec p,w≠0→n w=0→0<H.g p w w):
    let W:=(-(n l)) • k + (n k) • l
    n W=0 ∧ W≠0 ∧ 0<H.g p k l ∧ 0<H.g p k W ∧ 0<H.g p l W:=by
  let a:=-(n l)
  let b:=n k
  let W:=a • k+b • l
  have ap:0<a:=neg_pos.mpr lp
  have bp:0<b:=kp
  have normal:n W=0:=by dsimp [W,a,b];rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];ring
  have nz:W≠0:=by
    intro eq
    have z:=congrArg m eq
    change m (a • k+b • l)=m 0 at z
    rw [map_add,map_smul,map_smul,map_zero,one,smul_zero,zero_add,smul_eq_mul] at z
    exact (mul_ne_zero bp.ne' two) z
  have sym:H.g p l k=H.g p k l:=by obtain ⟨F,h⟩:=H.lorentz p;rw [h l k,h k l];simp only [mul_comm]
  have w₂:=sp W nz normal
  have pair:0<H.g p k l:=by
    have db:H.g p W W= (2*a*b)*H.g p k l:=by
      dsimp [W];simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,kn,ln,sym];ring
    rw [db] at w₂;exact pos_of_mul_pos_right w₂ (by positivity)
  refine ⟨normal,nz,pair,?_,?_⟩
  · change 0<H.g p k (a • k+b • l)
    simpa [map_add,map_smul,smul_eq_mul,kn] using mul_pos bp pair
  · change 0<H.g p l (a • k+b • l)
    simpa [map_add,map_smul,smul_eq_mul,ln,sym] using mul_pos ap pair

theorem ClassificationInput.the_same_actual_finite_section_covector_has_an_explicit_ordinary_inward_tangent_of_positive_pairing_with_its_true_future_null_generator
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (n:TVec p→L[ℝ] ℝ) (k:TVec p)
    (null:H.g p k k=0) (f:H.g p k (H.timeDirection p)<0) (cross:n k≠0):
    let W:TVec p:=(-(H.timeDirection p))+(n (H.timeDirection p)/n k) • k
    n W=0 ∧ 0<H.g p k W:=by
  constructor
  · simp only [map_add,map_neg,map_smul,smul_eq_mul,div_mul_cancel₀ _ cross,neg_add_cancel]
  · simp only [map_add,map_neg,map_smul,smul_eq_mul,null,mul_zero,add_zero];exact neg_pos.mpr f
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_same_actual_spacelike_finite_section_covector_selects_one_real_tangent_having_positive_physical_pairing_with_both_outgoing_corner_null_axes_without_any_wedge_invariant_section
