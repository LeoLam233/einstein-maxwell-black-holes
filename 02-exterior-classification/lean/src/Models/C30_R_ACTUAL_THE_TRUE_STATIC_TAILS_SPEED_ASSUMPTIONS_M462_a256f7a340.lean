import integration_tod3.RecoveryActualFinitePhysicalEndsConstructAllPuncturesForTheSameAtlas

/-! The topological part of the static development is separate from
the physical way of obtaining the limit on each actual marked tail.
The old undivided Killing quotient supplies the same limits directly,
so neither separate h-speed bounds nor a graph-clock extension should
be built into the covering theorem. The complements used for
compactness are complements of OPEN genuine tails. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000

structure KnActualStaticEndTopologicalReceipt {B:Type*} [TopologicalSpace B]
    (outer:SpaceModel→B) (R₀:ℝ) (k:ℕ) (Ω:Type*) [TopologicalSpace Ω] where
  cylinder : Fin k→ℝ×Ω→B
  height : Fin k→B→ℝ
  start : Fin k→ℝ
  cont : ∀i,ContinuousOn (cylinder i) (Ici (start i) ×ˢ (univ:Set Ω))
  ht : ∀i s,s≥start i→∀z,height i (cylinder i (s,z))=s
  tailOpen : ∀i s,s≥start i→IsOpen (actualRecoveryTail (cylinder i) s)
  sideOpen : ∀i s,s≥start i→IsOpen (actualRecoveryTail (cylinder i) s ∪ actualRecoveryTransverseCut (cylinder i) s)ᶜ
  separate : ∀i j,i≠j→∀s t,s≥start i→t≥start j→Disjoint (actualRecoveryTail (cylinder i) s) (actualRecoveryTail (cylinder j) t)
  compactCore : ∀T:ℝ,R₀≤T→∀n:ℕ,IsCompact ((⋃i,actualRecoveryTail (cylinder i) (start i+(n:ℝ)))∪actualWrittenOuterTail outer T n)ᶜ

theorem KnActualStaticEndTopologicalReceipt.the_actual_same_globally_developed_map_from_the_uniform_original_tail_limits_is_univalent_onto_the_complement_of_all_distinct_original_end_points
    {B Ω:Type*} [TopologicalSpace B] [T2Space B] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    {outer:SpaceModel→B} {R₀:ℝ} {k:ℕ}
    (E:KnActualStaticEndTopologicalReceipt outer R₀ k Ω)
    (Y:B→SpaceModel) (Yl:IsLocalHomeomorph Y)
    (ends:∀i,∃p:SpaceModel,∀W:Set SpaceModel,W∈𝓝 p→∃S,∀s≥S,∀z,Y (E.cylinder i (s,z))∈W)
    (O:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (R L:ℝ) (RR:R₀≤R) (L0:0≤L)
    (far:∀x,R<‖x‖→DifferentiableAt ℝ (Y∘outer) x ∧ ‖Y (outer x)-O x‖≤L ∧
      ‖fderiv ℝ (Y∘outer) x-O.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)) :
    ∃P:Fin k→SpaceModel,Injective P ∧
      (∀i V,V∈𝓝 (P i)→∃S,∀s≥S,∀z,Y (E.cylinder i (s,z))∈V) ∧
      ∃F:B≃ₜEndAvoid P,∀q,(F q).val=Y q := by
  classical
  choose P lim using ends
  let T:=fun i (n:ℕ)=>actualRecoveryTail (E.cylinder i) (E.start i+(n:ℝ))
  have anti(i:Fin k):Antitone (T i):=by
    intro n m h q
    rintro ⟨⟨t,z⟩,⟨hp,_⟩,rfl⟩
    refine ⟨(t,z),⟨?_,trivial⟩,rfl⟩
    have hn:(n:ℝ)≤m:=Nat.cast_le.mpr h
    change E.start i+(n:ℝ)<t
    linarith only [hn,show E.start i+(m:ℝ)<t from hp]
  have disc(i:Fin k)(V:Set SpaceModel)(hv:V∈𝓝 (P i)):∃n,∀q∈T i n,Y q∈V:=by
    obtain ⟨s,hs⟩:=lim i V hv
    obtain ⟨n,hn⟩:=exists_nat_gt (s-E.start i)
    refine ⟨n,?_⟩
    rintro _ ⟨⟨t,z⟩,⟨ht,_⟩,rfl⟩
    exact hs t (by linarith only [hn,show E.start i+(n:ℝ)<t from ht]) z
  obtain ⟨Q,rQ⟩:=actual_recovery_cut_homeomorph_from_real_ends Y Yl P T anti disc outer O R L L0 (E.compactCore R RR)
    (fun y hy=>(far y hy).2.1) (fun y hy=>(far y hy).1) (fun y hy=>(far y hy).2.2)
  obtain ⟨inj,F,r⟩:=actual_recovery_development_cylinder_global Y Yl P Q rQ E.cylinder E.height E.start
    E.cont E.ht E.tailOpen E.sideOpen E.separate lim
  exact ⟨P,inj,lim,F,r⟩

/-- Retain compatibility with the already verified direct
logarithmic h/lapse price and its original actual chart. -/
def ActualRecoveryOriginalCylinderEnds.actualStaticSameTopologicalReceipt
    {B Ω:Type*} [TopologicalSpace B] [TopologicalSpace Ω] {k:ℕ}
    {A:ActualSpatialMetricAtlas B} {N:B→ℝ} {outer:SpaceModel→B} {R₀:ℝ}
    (E:ActualRecoveryOriginalCylinderEnds A N outer R₀ k Ω) :
    KnActualStaticEndTopologicalReceipt outer R₀ k Ω :=
  ⟨E.cylinder,E.height,E.start,E.cont,E.ht,E.tailOpen,E.sideOpen,E.separate,E.compactCore⟩
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.KnActualStaticEndTopologicalReceipt.the_actual_same_globally_developed_map_from_the_uniform_original_tail_limits_is_univalent_onto_the_complement_of_all_distinct_original_end_points
#print axioms EMClassification.Tod3.Recovery.ActualRecoveryOriginalCylinderEnds.actualStaticSameTopologicalReceipt
