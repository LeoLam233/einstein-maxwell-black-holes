import integration_tod3.SpinActualSpaceCubeVolume

/-! One genuine finite cube contains any compact written chart
support. The cube is chosen before all trial functions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinCompactness
open scoped Topology
noncomputable section

theorem actualFilling_true_cube_contains_same_compact_image
    (K : Set SpaceModel) (KC : IsCompact K) :
    ∃ a b c L : ℝ,0<L ∧ K⊆actualSpaceCubeEquiv ⁻¹' cubeCell a b c L := by
  let E := actualSpaceCubeCL
  let Q := E '' K
  have qC : IsCompact Q := KC.image E.continuous
  obtain ⟨M,H⟩ := qC.exists_bound_of_continuousOn (f:=fun x : CubePoint=>x) continuous_id.continuousOn
  let m := max M 0+1
  have m0 : 0<m := by
    have n : 0≤max M 0 := le_max_right _ _
    dsimp only [m]
    linarith only [n]
  have eq : -m+2*m=m := by ring
  refine ⟨-m,-m,-m,2*m,(by positivity),?_⟩
  intro x hx
  let y := E x
  have hy : y∈Q := ⟨x,hx,rfl⟩
  have yb : ‖y‖<m :=
    (H y hy).trans_lt (by dsimp only [m]; linarith only [le_max_left M (0:ℝ)])
  have y₁ : |y.1.1|≤‖y‖ := by
    rw [←Real.norm_eq_abs,Prod.norm_def,Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have y₂ : |y.1.2|≤‖y‖ := by
    rw [←Real.norm_eq_abs,Prod.norm_def,Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have y₃ : |y.2|≤‖y‖ := by
    rw [←Real.norm_eq_abs,Prod.norm_def]
    exact le_max_right _ _
  change actualSpaceCubeEquiv x∈cubeCell (-m) (-m) (-m) (2*m)
  rw [actual_spaceCubeEquiv_sameCL]
  change y∈cubeCell (-m) (-m) (-m) (2*m)
  rw [cubeCell,eq]
  have b₁ := abs_lt.mp (y₁.trans_lt yb)
  have b₂ := abs_lt.mp (y₂.trans_lt yb)
  have b₃ := abs_lt.mp (y₃.trans_lt yb)
  exact ⟨⟨⟨b₁.1,b₁.2.le⟩,⟨b₂.1,b₂.2.le⟩⟩,⟨b₃.1,b₃.2.le⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_cube_contains_same_compact_image