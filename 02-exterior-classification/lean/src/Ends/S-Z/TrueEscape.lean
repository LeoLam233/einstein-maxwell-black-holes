import C30RSeatEndsPhysicalOrbitUnitTest
import Mathlib.Topology.Compactness.Compact
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- On any genuine section half-collar with original labelled finite face,
the reference cut escapes *uniformly in the whole compact angle* using
only the proper physical R20 section projection and radiuswise lifting.
The true zero-time reference cut itself need not have any physical
limit at the abstract bifurcation origin. -/
theorem the_reference_map_escapes_every_actual_quotient_compact_uniformly_by_properness_of_the_same_R20_section_not_by_properness_of_the_auxiliary_reference_cut
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C][CompactSpace C](r₀:ℝ)(positive:0<r₀)
    (l:C→edgeOf R.sectionSet)(J:ℝ×C→R.sectionSet)(physical:ℝ×C→M)
    (edge:∀y,physical (0,y)=(l y).val.point)
    (near:∀y,ContinuousWithinAt physical (Ici (0:ℝ) ×ˢ (univ:Set C)) (0,y))
    (honest:∀r,0<r→ r<r₀→∀y,(J (r,y)).val.val=physical (r,y))
    (b:ℝ×C→OrbitSpace H.flow H.outside)
    (lift:∀r,0<r→ r<r₀→∀y,∃z,b (r,y)=H.actualOrbitProjection (J (r,z)).val):
    ∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→
      ∃a>0,a<r₀ ∧ ∀r,0<r→ r<a→∀y,b (r,y)∉K:=by
  intro K kc
  let k:=(fun x:R.sectionSet=>H.actualOrbitProjection x.val) ⁻¹' K
  have kc':IsCompact k:=R.proper.isCompact_preimage kc
  let img:=(fun x:R.sectionSet=>x.val.val) '' k
  have comp:IsCompact img:=kc'.image (continuous_subtype_val.comp continuous_subtype_val)
  let ret:=fun z:ℝ×C=>(max 0 z.1,z.2)
  have rt:Continuous ret:=(continuous_const.max continuous_fst).prodMk continuous_snd
  have eq(y:C):ret (0,y)=(0,y):=by simp [ret]
  have prob(y:C):ContinuousAt (physical ∘ ret) (0,y):=by
    have belongs(z:ℝ×C):ret z∈Ici (0:ℝ) ×ˢ (univ:Set C):=⟨show (0:ℝ)≤max 0 z.1 from le_max_left _ _,mem_univ _⟩
    have m:ContinuousWithinAt physical (Ici (0:ℝ) ×ˢ (univ:Set C)) (ret (0,y)):=by rw [eq];exact near y
    exact Filter.Tendsto.comp m (tendsto_nhdsWithin_iff.mpr ⟨rt.tendsto (0,y),Eventually.of_forall belongs⟩)
  let good:=(physical ∘ ret) ⁻¹' imgᶜ
  have left:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior good:=by
    rintro ⟨x,y⟩ ⟨zero,_⟩
    have x0:x=0:=zero;subst x
    have outside:(physical ∘ ret) (0,y)∈imgᶜ:=by
      change physical (ret (0,y))∉img
      rw [eq,edge]
      rintro ⟨p,_,same⟩
      exact (l y).property.2 (same ▸ p.val.property)
    exact mem_interior_iff_mem_nhds.mpr ((prob y).preimage_mem_nhds (comp.isClosed.isOpen_compl.mem_nhds outside))
  obtain ⟨I,V,io,_,oz,full,uniform⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=C)) isOpen_interior left
  obtain ⟨ε,ep,ei⟩:=Metric.mem_nhds_iff.mp (io.mem_nhds (oz (mem_singleton 0)))
  let a:=min (ε/2) (r₀/2)
  have ap:0<a:=lt_min (half_pos ep) (half_pos positive)
  have short:a<r₀:=(min_le_right _ _).trans_lt (half_lt_self positive)
  refine ⟨a,ap,short,?_⟩
  intro r rp small y inK
  have between:r<r₀:=small.trans short
  obtain ⟨x,real⟩:=lift r rp between y
  have ir:r∈I:=ei (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rp];exact small.trans ((min_le_left _ _).trans_lt (half_lt_self ep)))
  have never:physical (ret (r,x))∉img:=interior_subset (uniform ⟨ir,full (mem_univ x)⟩)
  have fix:ret (r,x)=(r,x):=Prod.ext (max_eq_right rp.le) rfl
  apply never
  rw [fix]
  exact ⟨J (r,x),show H.actualOrbitProjection (J (r,x)).val∈K by rw [←real];exact inK,honest r rp between x⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_reference_map_escapes_every_actual_quotient_compact_uniformly_by_properness_of_the_same_R20_section_not_by_properness_of_the_auxiliary_reference_cut
