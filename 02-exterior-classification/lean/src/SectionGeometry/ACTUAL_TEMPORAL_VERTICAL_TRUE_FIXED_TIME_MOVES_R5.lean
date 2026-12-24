import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_JOINT_INVERSE_R3

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The actual fixed-time homeomorphism is the restriction of one
true open joint inverse, on the subspace with that time. -/
def actualS1_true_vertical_fixed_time_partial_homeomorph
    {X : Type*} [TopologicalSpace X]
    (a : OpenPartialHomeomorph (X×ℝ) (X×ℝ))
    (A : ∀ z∈a.source,(a z).2=z.2) (B : ∀ z∈a.target,(a.symm z).2=z.2)
    (t : ℝ) : OpenPartialHomeomorph X X := by
  let k := fun x : X=>(x,t)
  have kc : Continuous k := continuous_id.prodMk continuous_const
  have F (x : X) (X₀ : k x∈a.source) : k (a (k x)).1=a (k x) :=
    Prod.ext rfl (A _ X₀).symm
  have G (x : X) (X₀ : k x∈a.target) : k (a.symm (k x)).1=a.symm (k x) :=
    Prod.ext rfl (B _ X₀).symm
  refine
    { toPartialEquiv :=
        { toFun:=fun x=>(a (k x)).1, invFun:=fun x=>(a.symm (k x)).1,
          source:=k ⁻¹' a.source, target:=k ⁻¹' a.target,
          map_source':=?_, map_target':=?_, left_inv':=?_, right_inv':=?_ }
      open_source:=a.open_source.preimage kc
      open_target:=a.open_target.preimage kc
      continuousOn_toFun:=continuous_fst.comp_continuousOn (a.continuousOn.comp kc.continuousOn (fun _ h=>h))
      continuousOn_invFun:=continuous_fst.comp_continuousOn (a.continuousOn_symm.comp kc.continuousOn (fun _ h=>h)) }
  · intro x X
    change k (a (k x)).1∈a.target
    rw [F x X]
    exact a.map_source X
  · intro x X
    change k (a.symm (k x)).1∈a.source
    rw [G x X]
    exact a.map_target X
  · intro x X
    rw [F x X,a.left_inv X]
  · intro x X
    rw [G x X,a.right_inv X]

theorem actualS1_true_vertical_joint_inverse_provides_same_time_move
    {X : Type*} [TopologicalSpace X]
    (Φ : X×ℝ→X) (a : OpenPartialHomeomorph (X×ℝ) (X×ℝ))
    (A : ∀ z,a z=(Φ z,z.2)) (x : X) (t : ℝ) (X₀ : (x,t)∈a.source) :
    ∃ e : OpenPartialHomeomorph X X,
      x∈e.source ∧ (∀ y,e y=Φ (y,t)) := by
  have aa (z : X×ℝ) (_ : z∈a.source) : (a z).2=z.2 := by
    have eq := congrArg (fun y : X×ℝ=>y.2) (A z)
    exact eq
  have ab (z : X×ℝ) (Z : z∈a.target) : (a.symm z).2=z.2 := by
    have H := A (a.symm z)
    rw [a.right_inv Z] at H
    have eq := congrArg (fun y : X×ℝ=>y.2) H
    exact eq.symm
  refine ⟨actualS1_true_vertical_fixed_time_partial_homeomorph a aa ab t,X₀,?_⟩
  intro y
  have eq := congrArg (fun z : X×ℝ=>z.1) (A (y,t))
  exact eq

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_vertical_fixed_time_partial_homeomorph
#print axioms EMClassification.Tod4.actualS1_true_vertical_joint_inverse_provides_same_time_move
