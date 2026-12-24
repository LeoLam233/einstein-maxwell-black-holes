import RAY_ACTUAL_BACKSTEP_R2
import RAY_ACTUAL_JACOBI_READ_R3

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)


abbrev startState : GeodesicState := (L.D.coord x,L.v0)
abbrev stopState : GeodesicState := (L.D.coord y,L.v1)

theorem spray_regular : RegularSpray L.D.G L.D.O :=
  actualWritten_regularSpray H.g H.g_smooth H.lorentz L.D.center L.D.sub

theorem reverse_mem : geodesicStateScale (-1) L.stopState ∈ L.D.ivp.domain := by
  have hn : ‖(-1:ℝ) • L.v1‖ < L.D.B.δ := by
    rw [neg_one_smul,norm_neg]
    exact L.D.terminal_small L.src L.dst
  exact (L.D.B.src _ L.dst_mem _ hn).2

theorem back_eq : L.D.ivp.back L.stopState = L.startState := by
  have h : L.D.ivp.walk L.startState = L.stopState := L.arc_one
  rw [← h]
  exact L.D.ivp.back_walk L.spray_regular (L.D.B.log_domain L.src_mem L.dst_mem)
    (h.symm ▸ L.reverse_mem)

theorem reversible : L.D.ivp.reversible L.stopState :=
  ⟨L.reverse_mem,by rw [L.back_eq];exact L.D.B.log_domain L.src_mem L.dst_mem⟩

theorem jacobi_of_back {X Y P Q : SpaceTimeModel} {w : GeodesicState}
    (h₁ : H.g (H.coverPoint x0 y) L.k1 Y = 0) (h₂ : H.g (H.coverPoint x0 y) L.k1 Q = 0)
    (hY : w.1 = L.dstWrite Y) (hQ : covVariation L.D.G L.stopState w = L.dstWrite Q)
    (hX : (fderiv ℝ L.D.ivp.back L.stopState w).1 = L.srcWrite X)
    (hP : covVariation L.D.G L.startState (fderiv ℝ L.D.ivp.back L.stopState w) = L.srcWrite P) :
    ∃ j d, L.Jacobi X Y P Q j d := by
  obtain ⟨W,hW,hs,ht⟩ := L.D.ivp.linear_back L.spray_regular L.reversible w
  rw [L.back_eq] at hW
  refine ⟨varJ W,L.varD W,linear_jacobi hW ?_ ?_ ?_ ?_ h₁ h₂⟩
  · rw [varJ,hs];exact hX
  · rw [varJ,ht];exact hY
  · rw [varD,L.arc_zero,hs];exact hP
  · rw [varD,L.arc_one,ht];exact hQ

end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.spray_regular
#print axioms EMClassification.ClassificationInput.NormalLeg.reverse_mem
#print axioms EMClassification.ClassificationInput.NormalLeg.back_eq
#print axioms EMClassification.ClassificationInput.NormalLeg.reversible
#print axioms EMClassification.ClassificationInput.NormalLeg.jacobi_of_back
