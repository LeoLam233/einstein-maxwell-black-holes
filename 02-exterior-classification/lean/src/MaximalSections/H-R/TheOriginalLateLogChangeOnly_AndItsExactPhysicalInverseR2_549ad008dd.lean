import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {F G Q Y:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 [TopologicalSpace G][TopologicalSpace Q][ChartedSpace G Q]
 [TopologicalSpace Y][ChartedSpace (ℝ×ℝ) Y]

/-- All smoothness is proved at points of the same original late log
chart. Trimming the open product changes neither of its two written
functions, and therefore preserves the actual physical inverse. -/
theorem c30rTod5_the_same_original_log_reader_can_be_restricted_to_its_literal_late_product_in_both_smooth_directions
    (I:ModelWithCorners ℝ F G)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a b:ℝ)(ab:a<b)
    (target:e.target=Ioi a×ˢ(univ:Set Y))
    (smooth:∀s>b,∀y:Y,ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ×ℝ)) I ∞ e.symm (s,y) ∧
      ContMDiffAt I (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ×ℝ)) ∞ e (e.symm (s,y))):
    let A:=𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ×ℝ)
    ∃ k:OpenPartialHomeomorph Q (ℝ×Y),
      k.target=Ioi b×ˢ(univ:Set Y) ∧ k.source={q|q∈e.source ∧ b<(e q).1} ∧
      (⇑k)=(⇑e) ∧ (⇑k.symm)=(⇑e.symm) ∧
      ContMDiffOn I A ∞ k k.source ∧ ContMDiffOn A I ∞ k.symm k.target:=by
  intro A
  let U:=Ioi b×ˢ(univ:Set Y)
  have Uo:IsOpen U:=isOpen_Ioi.prod isOpen_univ
  let k:=(e.symm.restrOpen U Uo).symm
  have fit:U⊆e.target:=by rw [target];exact fun _ z=>⟨ab.trans z.1,z.2⟩
  have kt:k.target=U:=by
    change e.target∩U=U
    exact inter_eq_right.mpr fit
  have ks:k.source={q|q∈e.source ∧ b<(e q).1}:=by
    ext q
    constructor
    · intro h
      change q∈e.source∩e ⁻¹' U at h
      exact ⟨h.1,h.2.1⟩
    · intro h
      change q∈e.source∩e ⁻¹' U
      exact ⟨h.1,h.2,mem_univ _⟩
  refine ⟨k,kt,ks,rfl,rfl,?_,?_⟩
  · intro q hq
    have hp:(e q).1>b:=(ks ▸ hq).2
    have read:e.symm ((e q).1,(e q).2)=q:=e.left_inv (ks ▸ hq).1
    have md:ContMDiffAt I A ∞ e q:=read ▸ (smooth (e q).1 hp (e q).2).2
    exact md.contMDiffWithinAt
  · intro z hz
    have h:z∈U:=kt ▸ hz
    exact (smooth z.1 h.1 z.2).1.contMDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_log_reader_can_be_restricted_to_its_literal_late_product_in_both_smooth_directions
