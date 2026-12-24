import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "P₂" => ℝ×ℝ
local notation "I" => 𝓘(ℝ,ℝ×ℝ)

variable {C : Type*} [TopologicalSpace C] [ChartedSpace P₂ C]

/-- The patch used for the actual two-dimensional Rellich estimate can
be a literal Euclidean unit square. Its true center, affine length,
coordinate inverse, and original physical source are all retained. -/
theorem c30rTod5_every_actual_smooth_angular_room_contains_its_own_closed_unit_square_after_only_a_true_affine_rewriting
    (e : OpenPartialHomeomorph C P₂) (x : C) (X : x∈e.source)
    (fw : ContMDiffOn I I ∞ e e.source)
    (bk : ContMDiffOn I I ∞ e.symm e.target) :
    ∃ (E : OpenPartialHomeomorph C P₂) (a : ℝ), 0<a ∧
      E.source=e.source ∧ E x=((1/2:ℝ),(1/2:ℝ)) ∧
      (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)⊆E.target ∧
      (∀ y:C,e y=e x+a • (E y-((1/2:ℝ),(1/2:ℝ)))) ∧
      (∀ z:P₂,E.symm z=e.symm (e x+a • (z-((1/2:ℝ),(1/2:ℝ))))) ∧
      ContMDiffOn I I ∞ E E.source ∧ ContMDiffOn I I ∞ E.symm E.target := by
  obtain ⟨a,ap,A⟩:=Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source X))
  let o := e x
  let c : P₂ := ((1/2:ℝ),(1/2:ℝ))
  let f : P₂→P₂ := fun z=>o+a • (z-c)
  let g : P₂→P₂ := fun z=>c+a⁻¹ • (z-o)
  have fg (z:P₂) : f (g z)=z := by
    dsimp only [f,g]
    rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ap.ne',one_smul,add_sub_cancel]
  have gf (z:P₂) : g (f z)=z := by
    dsimp only [f,g]
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ap.ne',one_smul,add_sub_cancel]
  have fs:ContDiff ℝ ∞ f := by
    dsimp only [f]
    fun_prop
  have gs:ContDiff ℝ ∞ g := by
    dsimp only [g]
    fun_prop
  let F : P₂≃ₜP₂ := ⟨⟨f,g,gf,fg⟩,fs.continuous,gs.continuous⟩
  let T := F.symm.toOpenPartialHomeomorph
  let E := e.trans T
  have es : E.source=e.source := by simp [E,T,OpenPartialHomeomorph.trans_source]
  have ef (y:C) : E y=g (e y) := rfl
  have ei (z:P₂) : E.symm z=e.symm (f z) := rfl
  have et (z:P₂) : z∈E.target ↔ f z∈e.target := by
    change (z∈T.target ∧ T.symm z∈e.target)↔_
    simp [T,F]
  have center : E x=c := by rw [ef]; change c+a⁻¹ • (o-o)=c; simp
  have square : (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)⊆E.target := by
    intro z Z
    apply (et z).2
    apply A
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(o+a • (z-c))-o‖<a
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
    have p₁ : |z.1-(1/2:ℝ)|≤1/2 := abs_le.mpr ⟨by linarith only [Z.1.1],by linarith only [Z.1.2]⟩
    have p₂ : |z.2-(1/2:ℝ)|≤1/2 := abs_le.mpr ⟨by linarith only [Z.2.1],by linarith only [Z.2.2]⟩
    have norm : ‖z-c‖≤(1/2:ℝ) := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le p₁ p₂
    exact (mul_lt_mul_of_pos_left (norm.trans_lt (by norm_num)) ap).trans_eq (mul_one _)
  refine ⟨E,a,ap,es,center,square,?_,ei,?_,?_⟩
  · intro y; rw [ef]; exact (fg (e y)).symm
  · have q : ContMDiff I I ∞ g := contMDiff_iff_contDiff.mpr gs
    change ContMDiffOn I I ∞ (g∘e) E.source
    rw [es]
    exact q.comp_contMDiffOn fw
  · have q : ContMDiff I I ∞ f := contMDiff_iff_contDiff.mpr fs
    change ContMDiffOn I I ∞ (e.symm∘f) E.target
    exact bk.comp q.contMDiffOn (fun z hz=>(et z).1 hz)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_smooth_angular_room_contains_its_own_closed_unit_square_after_only_a_true_affine_rewriting