import C30RTod5TheTruePaddedExteriorCutoffTestsTheActualOldMaximalHeightWithItsOwnSmoothTruncationMultipliersR2
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

namespace EMClassification.Tod4
open Set Filter Function Topology Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][T2Space X][CompactSpace X]
  [ChartedSpace SpaceModel X][IsManifold CutModel ∞ X]

/-- The padded test of the same old height is produced on the
actual compact double. Its multiplier leaves the true far region
unchanged even at the seam. All deviations from the old height are
bounded on a fixed physical transition set or vanish at the core. -/
theorem c30rTod5_the_same_true_old_height_produces_its_padded_smooth_test_without_an_extra_boundary_condition
    (u:X→ℝ)(s:ContMDiff CutModel RModel ∞ u)
    (O K:Set X)(openO:IsOpen O)(closedK:IsClosed K)(nest:K⊆O)
    (M:ℝ)(Mp:0<M)(bound:∀x∈O\K,|u x|≤M):
    ∃v:X→ℝ,ContMDiff CutModel RModel ∞ v ∧
      (∀x∈K,v=ᶠ[𝓝 x] u) ∧
      (∀x∉O,v=ᶠ[𝓝 x] (fun _=>0)) ∧
      ∀x,|v x|≤M ∨ v=ᶠ[𝓝 x] u:=by
  have split:Disjoint Oᶜ K:=Set.disjoint_left.mpr (fun x ox kx=>ox (nest kx))
  obtain ⟨f,off,on₁,iv⟩:=
    exists_contMDiffMap_zero_one_nhds_of_isClosed CutModel (n:=⊤) openO.isClosed_compl closedK split
  let v:=fun x=>f x*u x
  have onK(x:X)(hx:x∈K):v=ᶠ[𝓝 x] u:=by
    have ev:∀ᶠ y in 𝓝 x,f y=1:=on₁.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [ev] with y hy
    simp [v,hy]
  have offO(x:X)(hx:x∉O):v=ᶠ[𝓝 x] (fun _=>0):=by
    have ev:∀ᶠ y in 𝓝 x,f y=0:=off.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [ev] with y hy
    simp [v,hy]
  refine ⟨v,f.contMDiff.mul s,onK,offO,?_⟩
  intro x
  by_cases xK:x∈K
  · exact Or.inr (onK x xK)
  by_cases xO:x∈O
  · left
    rw [show v x=f x*u x from rfl,abs_mul,abs_of_nonneg (iv x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (iv x).2).trans (bound x ⟨xO,xK⟩)
  · exact Or.inl (by rw [(offO x xO).eq_of_nhds,abs_zero];exact Mp.le)

/-- A pure technical continuation outside the true annulus is
unused by the old physical comparison. It agrees as a germ on 
every point of the real buffered Cartesian annulus. -/
theorem c30rTod5_one_continuous_extension_of_the_same_cartesian_old_height_preserves_its_entire_interior_germ
    (K:Set SpaceModel)(kc:IsClosed K)(u:SpaceModel→ℝ)(uc:ContinuousOn u K):
    ∃v:SpaceModel→ℝ,Continuous v ∧ EqOn v u K ∧
      ∀x∈interior K,v=ᶠ[𝓝 x] u:=by
  let U:ContinuousMap K ℝ:=⟨u∘Subtype.val,continuousOn_iff_continuous_restrict.mp uc⟩
  obtain ⟨V,eq⟩:=U.exists_extension (e:=Subtype.val) kc.isClosedEmbedding_subtypeVal
  have E:EqOn V u K:=fun x hx=>congrArg (fun f:ContinuousMap K ℝ=>f ⟨x,hx⟩) eq
  refine ⟨V,V.continuous,E,?_⟩
  intro x hx
  exact (isOpen_interior.eventually_mem hx).mono (fun y hy=>E (interior_subset hy))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_old_height_produces_its_padded_smooth_test_without_an_extra_boundary_condition
#print axioms EMClassification.Tod4.c30rTod5_one_continuous_extension_of_the_same_cartesian_old_height_preserves_its_entire_interior_germ
