import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {V E F W Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace W]
  [TopologicalSpace Z]
  (I:ModelWithCorners ℝ E V) (J:ModelWithCorners ℝ F W)
  {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V X] [ChartedSpace W Y]

/-- Choose the physical homeomorphism of the centre. Its inverse
germ equals each genuinely supplied neighbouring inverse germ on the
overlap: both invert the same map on an open room. Thus one and the
same signed physical writer has one actual bismooth restriction,
rather than a new physical reference selected at every point. -/
theorem c30rTod5_a_neighbourhood_of_true_local_inverse_germs_gives_one_open_bismooth_restriction_of_the_original_writer
    (G:X→Y) (x₀:X)
    (near:∀ᶠ x in 𝓝 x₀,∃e:OpenPartialHomeomorph X Y,
      x∈e.source ∧ G=ᶠ[𝓝 x] e ∧ ContMDiffAt I J ∞ G x ∧ ContMDiffAt J I ∞ e.symm (G x)) :
    ∃ e:OpenPartialHomeomorph X Y,∃ U:Set X,
      IsOpen U ∧ x₀∈U ∧ U⊆e.source ∧ EqOn G e U ∧
      ContMDiffOn I J ∞ e U ∧ ∀x∈U,ContMDiffAt J I ∞ e.symm (e x) := by
  obtain ⟨e,inE,same,_,_⟩:=near.self_of_nhds
  have N : {x|x∈e.source ∧ G x=e x ∧ ∃ e':OpenPartialHomeomorph X Y,
      x∈e'.source ∧ G=ᶠ[𝓝 x] e' ∧ ContMDiffAt I J ∞ G x ∧ ContMDiffAt J I ∞ e'.symm (G x)}∈𝓝 x₀ :=
    by filter_upwards [e.open_source.mem_nhds inE,same,near] with z h₀ h₁ h₂; exact ⟨h₀,h₁,h₂⟩
  obtain ⟨U,UN,Uo,Ux⟩:=mem_nhds_iff.mp N
  have Us : U⊆e.source:=fun y a=>(UN a).1
  have sameOn:EqOn G e U:=fun y a=>(UN a).2.1
  have Eg(y:X)(hy:y∈U):G=ᶠ[𝓝 y]e:=
    by filter_upwards [Uo.mem_nhds hy] with z hz; exact sameOn hz
  refine ⟨e,U,Uo,Ux,Us,sameOn,?_,?_⟩
  · intro y hy
    obtain ⟨e',a,b,s,r⟩:=(UN hy).2.2
    exact (s.congr_of_eventuallyEq (Eg y hy).symm).contMDiffWithinAt
  · intro y hy
    obtain ⟨e',ys,eq,fs,bs⟩:=(UN hy).2.2
    have sy : e y∈e.target:=e.map_source (Us hy)
    have raw:ContinuousAt e.symm (e y):=e.continuousOn_symm.continuousAt (e.open_target.mem_nhds sy)
    have f:Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have h:=raw.tendsto
      rwa [e.left_inv (Us hy)] at h
    have rows:e=ᶠ[𝓝 y]e':=(Eg y hy).symm.trans eq
    have b : e'.symm=ᶠ[𝓝 (e y)]e.symm := by
      filter_upwards [e.open_target.mem_nhds sy,f.eventually (e'.open_source.mem_nhds ys),f.eventually rows] with z h₀ h₁ h₂
      have r₀:e (e.symm z)=z:=e.right_inv h₀
      have r₁:e'.symm (e' (e.symm z))=e.symm z:=e'.left_inv h₁
      exact (congrArg (fun q:Y=>e'.symm q) (h₂.symm.trans r₀)).symm.trans r₁
    exact ((sameOn hy) ▸ bs).congr_of_eventuallyEq b.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_neighbourhood_of_true_local_inverse_germs_gives_one_open_bismooth_restriction_of_the_original_writer
