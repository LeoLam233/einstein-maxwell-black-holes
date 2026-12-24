import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {E V X Y:Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace V]
  [TopologicalSpace X] [ChartedSpace V X]
  [TopologicalSpace Y]

/-- A scalar explicitly read on the same open material inverse is
smooth at its actual physical event. In particular the conclusion
does not treat the inverse of a merely immersive horizon as a smooth
physical coordinate. -/
theorem c30rTod5_the_original_open_physical_inverse_transfers_each_of_its_exact_material_scalar_germs
    {F₀ W:Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [TopologicalSpace W] [ChartedSpace W Y]
    (I:ModelWithCorners ℝ E V) (L:ModelWithCorners ℝ F₀ W) (F:X→Y)
    (x:X) (G:OpenPartialHomeomorph X Y) (hx:x∈G.source)
    (same:F=ᶠ[𝓝 x]G) (b:ContMDiffAt L I ∞ G.symm (F x))
    (u:X→ℝ) (U:ContMDiffAt I 𝓘(ℝ) ∞ u x) (t:Y→ℝ)
    (read:(t∘F)=ᶠ[𝓝 x]u):
    ContMDiffAt L 𝓘(ℝ) ∞ t (F x) := by
  have ex:G x=F x:=same.self_of_nhds.symm
  have target:F x∈G.target:=ex ▸ G.map_source hx
  have back:G.symm (F x)=x:=by rw [←ex,G.left_inv hx]
  have T : Tendsto G.symm (𝓝 (F x)) (𝓝 x) := by
    have h:ContinuousAt G.symm (F x):=G.continuousOn_symm.continuousAt (G.open_target.mem_nhds target)
    have h':Tendsto G.symm (𝓝 (F x)) (𝓝 (G.symm (F x))):=h
    rwa [back] at h'
  have us:ContMDiffAt I 𝓘(ℝ) ∞ u (G.symm (F x)):=back.symm ▸ U
  have writes:t=ᶠ[𝓝 (F x)]u∘G.symm := by
    filter_upwards [G.open_target.mem_nhds target,T.eventually same,T.eventually read] with p a b₀ c
    have Fp : F (G.symm p)=p:=b₀.trans (G.right_inv a)
    exact (congrArg t Fp).symm.trans c
  exact (us.comp (F x) b).congr_of_eventuallyEq writes

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_open_physical_inverse_transfers_each_of_its_exact_material_scalar_germs
