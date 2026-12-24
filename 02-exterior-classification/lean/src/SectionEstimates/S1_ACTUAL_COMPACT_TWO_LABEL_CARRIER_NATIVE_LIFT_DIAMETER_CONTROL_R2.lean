import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A true projected compact carrier with at most two labels per
event does not permit a continuous short projected segment to jump
between separated labels. It is a bound for already lifted arcs,
not a claim of lift existence for arbitrary ambient curves. -/
theorem actualS1_compact_two_label_carrier_has_local_connected_lift_diameter_control
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    (K : Set X) (Kc : IsCompact K) (π : X→Y) (πc : ContinuousOn π K)
    (y : Y) (a b : X)
    (fiber : ∀ x∈K,π x=y→x=a∨x=b)
    (ε : ℝ) (ε0 : 0<ε) :
    ∃ U : Set Y,IsOpen U ∧ y∈U ∧
      ∀ T : Set X,T⊆K→IsPreconnected T→MapsTo π T U→
        ∀ x∈T,∀ z∈T,dist x z<ε := by
  classical
  have room (V : Set X) (Vo : IsOpen V) (f : ∀ x∈K,π x=y→x∈V) :
      ∃ U : Set Y,IsOpen U ∧ y∈U ∧ ∀ x∈K,π x∈U→x∈V := by
    let L := K\V
    let W := π '' L
    have Lc : IsCompact L := Kc.inter_right Vo.isClosed_compl
    have WC : IsClosed W := (Lc.image_of_continuousOn (πc.mono sdiff_subset)).isClosed
    have Y : y∉W := by rintro ⟨x,X,E⟩; exact X.2 (f x X.1 E)
    refine ⟨Wᶜ,WC.isOpen_compl,Y,fun x X P=>?_⟩
    by_contra not
    exact P ⟨x,⟨X,not⟩,rfl⟩
  by_cases h : a=b
  · let V := ball a (ε/3)
    have r0 : 0<ε/3 := by positivity
    obtain ⟨U,Uo,Y,Q⟩ := room V isOpen_ball (fun x X E=>by
      have q : x=a := (fiber x X E).elim id (fun h'=>h'.trans h.symm)
      rw [q]
      exact mem_ball_self r0)
    refine ⟨U,Uo,Y,fun T T₀ _ M x X z Z=>?_⟩
    have A : dist x a<ε/3 := Q x (T₀ X) (M X)
    have B : dist a z<ε/3 := by rw [dist_comm]; exact Q z (T₀ Z) (M Z)
    linarith only [dist_triangle x a z,A,B,ε0]
  · let r := min (ε/3) (dist a b/3)
    have r0 : 0<r := lt_min (by positivity) (div_pos (dist_pos.mpr h) (by norm_num))
    let A := ball a r
    let B := ball b r
    have AB : Disjoint A B := Set.disjoint_left.mpr (fun x X Y=>by
      have P : dist a x<r := by rw [dist_comm]; exact X
      have Q : dist x b<r := Y
      have G : r≤dist a b/3 := min_le_right _ _
      linarith only [dist_triangle a x b,P,Q,G,dist_nonneg (x:=a) (y:=b)])
    obtain ⟨U,Uo,Y,Q⟩ := room (A∪B) (isOpen_ball.union isOpen_ball) (fun x X E=>by
      rcases fiber x X E with e|e
      · exact Or.inl (e.symm ▸ mem_ball_self r0)
      · exact Or.inr (e.symm ▸ mem_ball_self r0))
    refine ⟨U,Uo,Y,fun T T₀ Tpre M x X0 z Z=>?_⟩
    have TT : T⊆A∪B := fun w W=>Q w (T₀ W) (M W)
    have rε : r≤ε/3 := min_le_left _ _
    have same (c : X) (P : x∈ball c r) (J : z∈ball c r) : dist x z<ε := by
      have J' : dist c z<r := by rw [dist_comm]; exact J
      have P' : dist x c<r := P
      linarith only [dist_triangle x c z,P',J',rε,ε0]
    have empty (TA : (T∩A).Nonempty) (TB : (T∩B).Nonempty) : False := by
      obtain ⟨w,W,AW,BW⟩ := Tpre A B isOpen_ball isOpen_ball TT TA TB
      exact Set.disjoint_left.mp AB AW BW
    rcases TT X0 with aX|bX <;> rcases TT Z with aZ|bZ
    · exact same a aX aZ
    · exact (empty ⟨x,X0,aX⟩ ⟨z,Z,bZ⟩).elim
    · exact (empty ⟨z,Z,aZ⟩ ⟨x,X0,bX⟩).elim
    · exact same b bX bZ

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_compact_two_label_carrier_has_local_connected_lift_diameter_control

