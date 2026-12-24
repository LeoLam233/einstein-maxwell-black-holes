import TOD2_REALIZATION_ACTUAL_CARTESIAN_BOTH_MANIFOLD_DERIVATIVES_ARE_RECIPROCAL

/- Work in the one model vector space E before moving the point. This
avoids transports of a tangent vector along a proof of point equality.
The maps, derivatives and tensor on both sides remain the original ones. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
local notation "E" => SpaceTimeModel

variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

omit [IsManifold STModel ∞ M] in
theorem original_actual_covariant_native_chart_both_tensor_readbacks
    (U:Opens E) (f:U→M) (I:IsOpenEmbedding f) (C:ChartDiffeo (range f) (U:Set E))
    (C₀:∀z:U,C.toFun (f z)=z.val ∧ C.invFun z.val=f z) (J:U→E≃L[ℝ]E)
    (C₁:∀z:U,∀u:E,(mfderiv STModel STModel C.invFun z.val u:E)=J z u)
    (S:MetricField M) (K:Cov2)
    (D:∀z:U,∀u v:E,S (f z) (J z u) (J z v)=chartB K z.val u v) :
    (∀x∈range f,∀u v:TVec x,S x u v=chartB K (C.toFun x)
      (mfderiv STModel STModel C.toFun x u) (mfderiv STModel STModel C.toFun x v)) ∧
    (∀z∈(U:Set E),∀u v:E,S (C.invFun z) (mfderiv STModel STModel C.invFun z u)
      (mfderiv STModel STModel C.invFun z v)=chartB K z u v) := by
  let V (x:M) (u v:E):ℝ:=S x u v
  have fw (z:U) (u:E) :
      (mfderiv STModel STModel C.toFun (f z) u:E)=(J z).symm u := by
    have T:=original_actual_native_chart_reciprocal_derivative_from_same_inverse U f I C C₀ J C₁ z ((J z).symm u)
    exact (congrArg (fun w:E=>(mfderiv STModel STModel C.toFun (f z) w:E))
      ((J z).apply_symm_apply u).symm).trans T
  constructor
  · rintro _ ⟨z,rfl⟩ u v
    let i:E:=(J z).symm u
    let j:E:=(J z).symm v
    exact (congrArg₂ (V (f z)) ((J z).apply_symm_apply u).symm ((J z).apply_symm_apply v).symm).trans
      ((D z i j).trans
        ((congrArg (fun a:E=>chartB K a i j) (C₀ z).1.symm).trans
          (congrArg₂ (fun a b:E=>chartB K (C.toFun (f z)) a b) (fw z u).symm (fw z v).symm)))
  · intro z Z u v
    let y:U:=⟨z,Z⟩
    let d (u:E):E:=mfderiv STModel STModel C.invFun y.val u
    exact (congrArg (fun x:M=>V x (d u) (d v)) (C₀ y).2).trans
      ((congrArg₂ (V (f y)) (C₁ y u) (C₁ y v)).trans (D y u v))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_covariant_native_chart_both_tensor_readbacks
