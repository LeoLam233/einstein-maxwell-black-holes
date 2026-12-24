import GEODESIC_ACTUAL_LIFTED_RADIAL_PIECE_R2

open Set
namespace EMClassification

/-- If a connected portion of a causal diamond avoids the only
boundary of a closed tube, it cannot join the two sides. -/
theorem actual_closed_barrier {Y : Type*} [TopologicalSpace Y]
    {K T U : Set Y} (hK : IsPreconnected K) (hT : IsClosed T) (hU : IsOpen U)
    (hsub : U ⊆ T) (hi : (K ∩ U).Nonempty) (ho : (K ∩ Tᶜ).Nonempty) :
    ∃ x ∈ K, x ∈ T ∧ x ∉ U := by
  by_contra! h
  have hcov : K ⊆ U ∪ Tᶜ := by
    intro y hy
    by_cases e : y ∈ T
    · exact Or.inl (h y hy e)
    · exact Or.inr e
  obtain ⟨_,_,ha,hb⟩ := hK U Tᶜ hU hT.isOpen_compl hcov hi ho
  exact hb (hsub ha)

end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput


section
variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)
    {x y z : actualPathClassCover x0}

theorem coverReach_antisymm (h : H.coverReach x0 x y) (k : H.coverReach x0 y x) : x = y := by
  let _ : T2Space M := H.hausdorff
  let p := actualPathClassProjection x0
  have he := actualRelativeCausal_antisymm H.g H.timeDirection H.outside H.globally_hyperbolic.1
    (actualCoverProjectedReach_forget H.g H.timeDirection H.outside p h)
    (actualCoverProjectedReach_forget H.g H.timeDirection H.outside p k)
  exact actualCoverProjectedReach_eq_of_projection_eq H.g H.timeDirection H.outside
    H.globally_hyperbolic.1 p h he

theorem coverReach_bridge (h : H.coverReach x0 x y) :
    ∃ K : Set (actualPathClassCover x0), IsPreconnected K ∧ x ∈ K ∧ y ∈ K ∧
    ∀ z ∈ K, H.coverReach x0 x z ∧ H.coverReach x0 z y := by
  have chain := H.normalChain_reach x0 h
  clear h
  induction chain with
  | refl =>
    refine ⟨{x},isPreconnected_singleton,mem_singleton _,mem_singleton _,?_⟩
    rintro z hz
    have he : z = x := mem_singleton_iff.mp hz
    subst z
    exact ⟨Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
  | @tail u v _ e ih =>
    obtain ⟨L⟩ := e
    obtain ⟨K,hK,hx,hu,hj⟩ := ih
    let A := L.lifted '' Icc (0:ℝ) 1
    have hA : IsPreconnected A := isPreconnected_Icc.image L.lifted L.lifted_cont
    have huA : u ∈ A := ⟨0,left_mem_Icc.mpr zero_le_one,L.lifted_zero⟩
    have hvA : v ∈ A := ⟨1,right_mem_Icc.mpr zero_le_one,L.lifted_one⟩
    refine ⟨K ∪ A,IsPreconnected.union u hu huA hK hA,Or.inl hx,Or.inr hvA,?_⟩
    rintro z (hz|⟨t,ht,rfl⟩)
    · exact ⟨(hj z hz).1,Relation.ReflTransGen.trans (hj z hz).2 L.link⟩
    · exact ⟨Relation.ReflTransGen.trans (hj u hu).1 (L.lifted_between t ht).1,
        (L.lifted_between t ht).2⟩

end
namespace ActualFirstConnector
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualFirstConnector x0 hR)

theorem avoids_first_interior {T U : Set (actualPathClassCover x0)}
    (hT : IsClosed T) (hU : IsOpen U) (hsub : U ⊆ T)
    (hboundary : ∀ z ∈ T, z ∉ U → ∃ (t : ℝ) (u : ActualEndUnitSphere),
      H.actualCoverOrbitEval x0 t (E.first u) = z)
    (ho : E.finish ∉ T)
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.start) :
    x ∉ U := by
  intro h
  obtain ⟨K,hK,hx,hb,hKj⟩ := H.coverReach_bridge x0 h₂
  obtain ⟨z,hz,ht,hu⟩ := actual_closed_barrier hK hT hU hsub ⟨x,hx,h⟩ ⟨E.finish,hb,ho⟩
  obtain ⟨t,u,rfl⟩ := hboundary z ht hu
  obtain ⟨hl,hr⟩ := hKj _ hz
  have he := (E.first_tube t u (Relation.ReflTransGen.trans h₁ hl) hr).2
  rw [he] at hl
  exact hne (H.coverReach_antisymm x0 hl h₁)

theorem avoids_last_interior {T U : Set (actualPathClassCover x0)}
    (hT : IsClosed T) (hU : IsOpen U) (hsub : U ⊆ T)
    (hboundary : ∀ z ∈ T, z ∉ U → ∃ (t : ℝ) (u : ActualEndUnitSphere),
      H.actualCoverOrbitEval x0 t (E.last u) = z)
    (ho : E.start ∉ T)
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    x ∉ U := by
  intro h
  obtain ⟨K,hK,ha,hx,hKj⟩ := H.coverReach_bridge x0 h₁
  obtain ⟨z,hz,ht,hu⟩ := actual_closed_barrier hK hT hU hsub ⟨x,hx,h⟩ ⟨E.start,ha,ho⟩
  obtain ⟨t,u,rfl⟩ := hboundary z ht hu
  obtain ⟨hl,hr⟩ := hKj _ hz
  have he := (E.last_tube t u hl (Relation.ReflTransGen.trans hr h₂)).2
  rw [he] at hr
  exact hne (H.coverReach_antisymm x0 h₂ hr)

end ActualFirstConnector
end ClassificationInput
end EMClassification
#print axioms EMClassification.actual_closed_barrier
#print axioms EMClassification.ClassificationInput.coverReach_antisymm
#print axioms EMClassification.ClassificationInput.coverReach_bridge
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.avoids_first_interior
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.avoids_last_interior
