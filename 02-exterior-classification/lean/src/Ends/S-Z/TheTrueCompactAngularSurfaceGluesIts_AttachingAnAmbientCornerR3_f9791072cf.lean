import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Geometry.Manifold.PartitionOfUnity
open Set Filter Function Metric Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "N₂" => (ℝ×ℝ)

private theorem wholeUniformNormalFilter {C:Type*}[TopologicalSpace C](K:Set C)(kc:IsCompact K)
    (P:N₂×C→Prop)(germ:∀y∈K,∀ᶠ z:N₂×C in 𝓝 (0,y),P z):
    ∀ᶠ v:N₂ in 𝓝 0,∀y∈K,P (v,y):=by
  let O:=interior {z:N₂×C|P z}
  have zero:({(0:N₂)}:Set N₂)×ˢK⊆O:=by
    rintro ⟨n,y⟩ ⟨hn,hy⟩
    have e:n=0:=hn
    subst n
    exact mem_interior_iff_mem_nhds.mpr (germ y hy)
  obtain ⟨I,V,io,_,at0,inner,room⟩:=generalized_tube_lemma isCompact_singleton kc isOpen_interior zero
  filter_upwards [io.mem_nhds (at0 (mem_singleton (0:N₂)))] with v hv
  exact fun y hy=>interior_subset (room ⟨hv,inner hy⟩)

/-- An abstract completed zero section need not embed in M (or have any
ambient point at all). Only its ORIGINAL positive quadrant maps are glued.
Agreement and physical validity are local germs near the closed overlaps;
the finite shrunken cover and a single radius for all actual labels and
both positive normal coordinates are produced, not assumed. -/
theorem a_compact_angular_surface_and_its_pairwise_compatible_true_physical_normal_flights_give_a_single_uniform_open_quadrant_tube_with_the_same_local_readers
    {C M:Type*}[TopologicalSpace C][CompactSpace C][T2Space C]
    (U:C→Set C)(uo:∀i,IsOpen (U i))(ctr:∀i,i∈U i)
    (J:C→N₂×C→M)(O:Set M)
    (inside:∀i y,y∈U i→∀ᶠ z:N₂×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→J i z∈O)
    (matchAt:∀i j y,y∈U i→y∈U j→∀ᶠ z:N₂×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→J i z=J j z):
    ∃(F:Finset C)(K:C→Set C)(ε:ℝ)(f:N₂×C→M),0<ε ∧
      (∀i,IsCompact (K i) ∧ K i⊆U i) ∧ (∀y:C,∃i∈F,y∈interior (K i)) ∧
      ∀v:N₂,0<v.1→v.1<ε→0<v.2→v.2<ε→
        (∀y:C,f (v,y)∈O) ∧ ∀i∈F,∀y∈K i,f (v,y)=J i (v,y):=by
  classical
  have first(i:C):∃K:Set C,IsCompact K ∧ i∈interior K ∧ K⊆U i:=by
    obtain ⟨K,kc,_,inside,sub⟩:=exists_compact_closed_between (isCompact_singleton (x:=i)) (uo i) (singleton_subset_iff.mpr (ctr i))
    exact ⟨K,kc,inside (mem_singleton i),sub⟩
  choose K kC ki sub using first
  have covers:(univ:Set C)⊆⋃i,interior (K i):=fun y _=>mem_iUnion.mpr ⟨y,ki y⟩
  obtain ⟨F,full⟩:=isCompact_univ.elim_finite_subcover (fun i=>interior (K i)) (fun _=>isOpen_interior) covers
  have get(y:C):∃i∈F,y∈interior (K i):=by
    obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (full (mem_univ y))
    exact ⟨i,hi,hy⟩
  choose idx live lid using get
  let f:=fun z:N₂×C=>J (idx z.2) z
  have terms(i:↥F):∀ᶠ v:N₂ in 𝓝 0,∀y∈K i.val,0<v.1→0<v.2→J i.val (v,y)∈O:=
    wholeUniformNormalFilter (K i.val) (kC i.val) (fun z=>0<z.1.1→0<z.1.2→J i.val z∈O)
      (fun y hy=>inside i.val y (sub i.val hy))
  have pairs(i j:↥F):∀ᶠ v:N₂ in 𝓝 0,∀y∈K i.val∩K j.val,0<v.1→0<v.2→J i.val (v,y)=J j.val (v,y):=
    wholeUniformNormalFilter (K i.val∩K j.val) ((kC i.val).inter_right (kC j.val).isClosed)
      (fun z=>0<z.1.1→0<z.1.2→J i.val z=J j.val z)
      (fun y hy=>matchAt i.val j.val y (sub i.val hy.1) (sub j.val hy.2))
  have whole:∀ᶠ v:N₂ in 𝓝 0,
      (∀i:↥F,∀y∈K i.val,0<v.1→0<v.2→J i.val (v,y)∈O) ∧
       ∀i j:↥F,∀y∈K i.val∩K j.val,0<v.1→0<v.2→J i.val (v,y)=J j.val (v,y):=
    (Filter.eventually_all.mpr terms).and (Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (pairs i)))
  obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp whole
  refine ⟨F,K,ε,f,ep,fun i=>⟨kC i,sub i⟩,(fun y=>⟨idx y,live y,lid y⟩),?_⟩
  intro v va vε vb vε'
  have vball:v∈Metric.ball (0:N₂) ε:=by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_pos va,abs_of_pos vb] using And.intro vε vε'
  obtain ⟨all,agree⟩:=ball vball
  exact ⟨fun y=>all ⟨idx y,live y⟩ y (interior_subset (lid y)) va vb,
    fun i hi y hy=>agree ⟨idx y,live y⟩ ⟨i,hi⟩ y ⟨interior_subset (lid y),hy⟩ va vb⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_compact_angular_surface_and_its_pairwise_compatible_true_physical_normal_flights_give_a_single_uniform_open_quadrant_tube_with_the_same_local_readers
