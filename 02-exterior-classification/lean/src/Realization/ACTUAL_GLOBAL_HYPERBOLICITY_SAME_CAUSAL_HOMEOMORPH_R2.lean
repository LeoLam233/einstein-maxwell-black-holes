import INPUT_FOUNDATION

/-! Transfer genuine global hyperbolicity along a homeomorphism of
the same physical confined causal words. Both parts use the actual
relative open exterior, not ambient causal compactness. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel X] [ChartedSpace SpaceTimeModel Y]

theorem actual_PH_global_hyperbolicity_of_same_causal_homeomorphism
    (g:MetricField X) (v:(x:X)→TVec x) (G:MetricField Y) (V:(y:Y)→TVec y)
    (D:Set X) (E:Set Y) (F:D≃ₜ E)
    (h:∀x y:D,CausalIn g v D x y↔CausalIn G V E (F x) (F y))
    (H:GlobalHyperbolicityOn g v D) :
    GlobalHyperbolicityOn G V E := by
  refine ⟨?_,?_⟩
  · intro p O O₀ pO
    have OP:IsOpen (F ⁻¹' O):=O₀.preimage F.continuous
    have pP : F.symm p∈F ⁻¹' O := by
      change F (F.symm p)∈O
      rw [F.apply_symm_apply]
      exact pO
    obtain ⟨B,B₀,pB,BO,BC⟩:=H.1 (F.symm p) (F ⁻¹' O) OP pP
    refine ⟨F '' B,F.isOpenMap B B₀,⟨F.symm p,pB,F.apply_symm_apply p⟩,?_,?_⟩
    · rintro _ ⟨x,X,rfl⟩
      exact BO X
    · rintro _ ⟨x,X,rfl⟩ _ ⟨y,Y',rfl⟩ q xq qy
      have e : F (F.symm q)=q:=F.apply_symm_apply q
      have a : CausalIn g v D x (F.symm q):=(h x (F.symm q)).mpr (e.symm ▸ xq)
      have b : CausalIn g v D (F.symm q) y:=(h (F.symm q) y).mpr (e.symm ▸ qy)
      exact ⟨F.symm q,BC x X y Y' (F.symm q) a b,e⟩
  · intro p q
    let a:=F.symm p
    let b:=F.symm q
    have A:F a=p:=F.apply_symm_apply p
    have B:F b=q:=F.apply_symm_apply q
    have eq : {r:E|CausalIn G V E p r∧CausalIn G V E r q} =
        F '' {r:D|CausalIn g v D a r∧CausalIn g v D r b} := by
      ext r
      constructor
      · intro T
        have R:F (F.symm r)=r:=F.apply_symm_apply r
        refine ⟨F.symm r,⟨(h a _).mpr ?_,(h _ b).mpr ?_⟩,R⟩
        · rw [A,R]
          exact T.1
        · rw [B,R]
          exact T.2
      · rintro ⟨u,⟨L,R⟩,rfl⟩
        change CausalIn G V E p (F u)∧CausalIn G V E (F u) q
        rw [←A,←B]
        exact ⟨(h a u).mp L,(h u b).mp R⟩
    rw [eq]
    exact (H.2 a b).image F.continuous

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_PH_global_hyperbolicity_of_same_causal_homeomorphism
