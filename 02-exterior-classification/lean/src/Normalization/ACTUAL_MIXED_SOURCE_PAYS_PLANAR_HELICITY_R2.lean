import TOD2_NORM_ORIGINAL_FIXED_TRANSVERSE_MIXED_SOURCE

/-! Use the actual spacetime Maxwell wedge to price the
mixed dω entry. No primitive off the real plane is needed:
only the two physical vertical readings and that plane's
genuine derivative appear in the estimate. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4680
set_option maxHeartbeats 3800000
local notation "U" => NormTransverseCylinder
local notation "V" => SpaceTimeModel

theorem norm_actual_mixed_source_cost_from_same_planar_scalar
    (P:U→V) (W A B:SectionCovector V) (x:U)
    (p:ContDiffAt ℝ 2 P x) (w:DifferentiableAt ℝ W (P x)) (i:Fin 2)
    (src:∀u v,sectionExteriorAt W (P x) u v=
        4*(A (P x) u*B (P x) v-A (P x) v*B (P x) u))
    (L:ℝ)
    (av:|A (P x) (fderiv ℝ P x (normTransverseVerticalDirection))|≤L)
    (bv:|B (P x) (fderiv ℝ P x (normTransverseVerticalDirection))|≤L)
    (h:ℂ)
    (rd:h=(A (P x) (fderiv ℝ P x (normTransverseHorizDirection i)):ℂ)+
      Complex.I*(B (P x) (fderiv ℝ P x (normTransverseHorizDirection i)):ℂ)) :
    let D := fun y=>sectionPullOne P W y normTransverseVerticalDirection
    let O := fun y=>sectionPullOne P W y (normTransverseHorizDirection i)
    |fderiv ℝ O x normTransverseVerticalDirection-
      fderiv ℝ D x (normTransverseHorizDirection i)|≤8*L*‖h‖ := by
  intro D O
  let U₀ := fderiv ℝ P x normTransverseVerticalDirection
  let U₁ := fderiv ℝ P x (normTransverseHorizDirection i)
  have W₀ : DifferentiableAt ℝ (sectionPullOne P W) x :=
    ((w.comp x (p.differentiableAt (by decide))).clm_comp
      ((p.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)))
  have localEq := norm_sectionExterior_reads_slot_partials (sectionPullOne P W) x
    normTransverseVerticalDirection (normTransverseHorizDirection i) W₀
  have natural := sectionExteriorOne_pull P W x normTransverseVerticalDirection
    (normTransverseHorizDirection i) p w
  have e : fderiv ℝ O x normTransverseVerticalDirection-fderiv ℝ D x (normTransverseHorizDirection i)=
      4*(A (P x) U₀*B (P x) U₁-A (P x) U₁*B (P x) U₀) :=
    localEq.symm.trans (natural.trans (src U₀ U₁))
  have hf : h.re=A (P x) U₁ := by rw [rd];simp [U₁,Complex.mul_re]
  have hi : h.im=B (P x) U₁ := by rw [rd];simp [U₁,Complex.mul_im]
  have A₁ : |A (P x) U₁|≤‖h‖ := hf ▸ Complex.abs_re_le_norm h
  have B₁ : |B (P x) U₁|≤‖h‖ := hi ▸ Complex.abs_im_le_norm h
  have L₀ : 0≤L := (abs_nonneg _).trans av
  rw [e,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)).trans ?_
  rw [abs_mul,abs_mul]
  have P₁ := mul_le_mul av B₁ (abs_nonneg _) L₀
  have P₂ := mul_le_mul A₁ bv (abs_nonneg _) (norm_nonneg h)
  linarith only [P₁,P₂]

end
end EMClassification
#print axioms EMClassification.norm_actual_mixed_source_cost_from_same_planar_scalar
