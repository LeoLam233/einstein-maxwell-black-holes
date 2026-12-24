
import GEODESIC_ACTUAL_LORENTZ_NONDEGENERACY
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! At one actual point the kernel of the real clock is a genuine
three-dimensional subspace. Orthogonalize the restriction of the same
bilinear form there, without choosing an auxiliary ambient Lorentz
metric. -/
namespace EMClassification.ConverseGlue
open Set Function Module
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem actual_clock_kernel_has_three_dimensions (l:E→L[ℝ]ℝ) (V:E) (L:l V=1) :
    finrank ℝ l.toLinearMap.ker=3 := by
  have Y : Surjective l.toLinearMap := by
    intro a
    refine ⟨a • V,?_⟩
    change l (a • V)=a
    rw [map_smul,L,smul_eq_mul,mul_one]
  have A := l.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 Y,finrank_top,Module.finrank_self,finrank_euclideanSpace_fin] at A
  omega

def actualClockKernelBilinear (B:E→L[ℝ]E→L[ℝ]ℝ) (l:E→L[ℝ]ℝ) :
    LinearMap.BilinForm ℝ l.toLinearMap.ker where
  toFun x := (B x.val).toLinearMap.comp l.toLinearMap.ker.subtype
  map_add' u v := by ext w; exact congrArg (fun Q:E→L[ℝ]ℝ=>Q w.val) (map_add B u.val v.val)
  map_smul' r u := by ext w; exact congrArg (fun Q:E→L[ℝ]ℝ=>Q w.val) (map_smul B r u.val)

theorem actual_clock_kernel_has_true_spatial_orthogonal_basis
    (B:E→L[ℝ]E→L[ℝ]ℝ) (l:E→L[ℝ]ℝ) (V:E) (L:l V=1)
    (S:∀u v,B u v=B v u)
    (pos:∀u,l u=0→u≠0→0<B u u) :
    ∃ b:Basis (Fin 3) ℝ l.toLinearMap.ker,
      (∀i,0<B (b i).val (b i).val) ∧
      (∀i j,i≠j→B (b i).val (b j).val=0) := by
  let Q:=actualClockKernelBilinear B l
  have Qs : Q.IsSymm := ⟨fun u v=>S u.val v.val⟩
  let _ : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,h⟩:=LinearMap.BilinForm.exists_orthogonal_basis Qs
  let e := finCongr (actual_clock_kernel_has_three_dimensions l V L)
  let d := b.reindex e
  refine ⟨d,?_,?_⟩
  · intro i
    apply pos
    · exact (d i).property
    · intro z
      exact d.ne_zero i (Subtype.ext z)
  · intro i j ij
    have H := h (show e.symm i≠e.symm j from fun a=>ij (e.symm.injective a))
    have R : B (b (e.symm i)).val (b (e.symm j)).val=0 := by
      change Q (b (e.symm i)) (b (e.symm j))=0
      exact H
    simpa only [d,Basis.reindex_apply] using R

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_clock_kernel_has_three_dimensions
#print axioms EMClassification.ConverseGlue.actual_clock_kernel_has_true_spatial_orthogonal_basis
