import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic

/-! C30R L4826–4833: the actual algebraic step of killing the
mod-two obstruction once the geometric boundary spheres are
known to generate two-cycles modulo boundaries. This does not
stand for the missing geometric relative-duality theorem or the
construction of the physical spin transitions. -/
namespace EMClassification.Tod3.SpinObstructionPoly
open Set Function

theorem linear_functional_coboundary_of_kills_cycles
    {K : Type*} {C₂ : Type*} {C₁ : Type*} [Field K] [AddCommGroup C₂] [Module K C₂]
    [AddCommGroup C₁] [Module K C₁] (d₂ : C₂→ₗ[K]C₁) (φ : C₂→ₗ[K]K)
    (vanish : LinearMap.ker d₂≤LinearMap.ker φ) :
    ∃ β : C₁→ₗ[K]K,β.comp d₂=φ := by
  let W := LinearMap.range d₂
  obtain ⟨V,J⟩ := Submodule.exists_isCompl W
  let Q := (LinearMap.ker d₂).liftQ φ vanish
  let T := d₂.quotKerEquivRange
  let P := W.projectionOnto V J
  refine ⟨Q.comp (T.symm.toLinearMap.comp P),?_⟩
  ext z
  have E : P (d₂ z)=T (Submodule.Quotient.mk z) := by
    have L : d₂ z∈W := LinearMap.mem_range_self d₂ z
    rw [show P (d₂ z)=⟨d₂ z,L⟩ from W.projectionOnto_apply_of_mem_left J L]
    apply Subtype.ext
    exact (d₂.quotKerEquivRange_apply_mk z).symm
  change Q (T.symm (P (d₂ z)))=φ z
  rw [E,T.symm_apply_apply]
  exact (LinearMap.ker d₂).liftQ_apply φ z

theorem genuine_mod_two_cocycle_coboundary_from_boundary_generators
    {C₃ : Type*} {C₂ : Type*} {C₁ : Type*} {I : Type*}
    [AddCommGroup C₃] [Module (ZMod 2) C₃]
    [AddCommGroup C₂] [Module (ZMod 2) C₂] [AddCommGroup C₁] [Module (ZMod 2) C₁]
    (d₃ : C₃→ₗ[ZMod 2]C₂) (d₂ : C₂→ₗ[ZMod 2]C₁)
    (sphereChains : I→C₂) (φ : C₂→ₗ[ZMod 2]ZMod 2)
    (generation : LinearMap.ker d₂≤Submodule.span (ZMod 2) (range sphereChains)⊔LinearMap.range d₃)
    (cocycle : ∀ z,φ (d₃ z)=0) (spheres : ∀ i,φ (sphereChains i)=0) :
    ∃ β : C₁→ₗ[ZMod 2]ZMod 2,β.comp d₂=φ := by
  refine linear_functional_coboundary_of_kills_cycles (K:=ZMod 2) d₂ φ ?_
  refine generation.trans (sup_le ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (spheres i)
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (cocycle x)

#print axioms linear_functional_coboundary_of_kills_cycles
#print axioms genuine_mod_two_cocycle_coboundary_from_boundary_generators
end EMClassification.Tod3.SpinObstructionPoly
