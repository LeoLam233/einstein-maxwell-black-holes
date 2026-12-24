import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EMClassification.ConverseGlue
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {X C D:Type*} [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace D]

theorem original_collar_separates_actual_exterior_point
    (e:OpenPartialHomeomorph C X) (ρX:X→ℝ) (ρC:C→ℝ)
    (x:X) (c:C) (interior:0<ρX x) (beyond:ρC c≤0)
    (cX:Continuous ρX) (cC:Continuous ρC)
    (ρ:∀p∈e.source,ρX (e p)=ρC p) :
    ∃(U:Set X) (V:Set C),IsOpen U∧IsOpen V∧x∈U∧c∈V∧
      Disjoint U (e '' (e.source∩V)) := by
  let d := ρX x/2
  let U := ρX ⁻¹' Ioi d
  let V := ρC ⁻¹' Iio d
  refine ⟨U,V,isOpen_Ioi.preimage cX,isOpen_Iio.preimage cC,?_,?_,?_⟩
  · exact half_lt_self interior
  · exact beyond.trans_lt (half_pos interior)
  · rw [Set.disjoint_left]
    rintro y hy ⟨p,⟨hp,hV⟩,rfl⟩
    change d<ρX (e p) at hy
    rw [ρ p hp] at hy
    exact (not_lt_of_ge hy.le) hV

theorem original_collar_separates_distinct_ends
    (e:OpenPartialHomeomorph C X) (f:OpenPartialHomeomorph D X) (c:C) (d:D)
    (dis:Disjoint e.target f.target) :
    ∃(U:Set C) (V:Set D),IsOpen U∧IsOpen V∧c∈U∧d∈V∧
      Disjoint (e '' (e.source∩U)) (f '' (f.source∩V)) := by
  refine ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,?_⟩
  exact dis.mono (by rintro _ ⟨p,h,rfl⟩;exact e.map_source h.1)
    (by rintro _ ⟨p,h,rfl⟩;exact f.map_source h.1)

theorem original_opposite_signed_collars_separate_near_actual_root
    (e:OpenPartialHomeomorph C X) (f:OpenPartialHomeomorph D X)
    (ρ τ:X→ℝ) (rPlus wPlus:C→ℝ) (rMinus wMinus:D→ℝ) (G:ℝ→ℝ)
    (c:C) (d:D) (c0:rPlus c≤0) (d0:rMinus d≤0)
    (cR:Continuous rPlus) (dR:Continuous rMinus) (cw:Continuous wPlus) (dw:Continuous wMinus)
    (eR:∀p∈e.source,0<ρ (e p) ∧ ρ (e p)=rPlus p)
    (ew:∀p∈e.source,wPlus p=τ (e p)+G (ρ (e p)))
    (fw:∀p∈f.source,wMinus p=τ (f p)-G (ρ (f p)))
    (sep:∀ A B : ℝ, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ,
      |t+G r|≤A→|t-G r|≤B→False) :
    ∃(U:Set C) (V:Set D),IsOpen U∧IsOpen V∧c∈U∧d∈V∧
      Disjoint (e '' (e.source∩U)) (f '' (f.source∩V)) := by
  let A := |wPlus c|+1
  let B := |wMinus d|+1
  obtain ⟨δ,dδ,hδ⟩ := sep A B
  let U := rPlus ⁻¹' Iio δ ∩ (fun p=>|wPlus p|) ⁻¹' Iio A
  let V := rMinus ⁻¹' Iio δ ∩ (fun p=>|wMinus p|) ⁻¹' Iio B
  refine ⟨U,V,(isOpen_Iio.preimage cR).inter (isOpen_Iio.preimage cw.abs),
    (isOpen_Iio.preimage dR).inter (isOpen_Iio.preimage dw.abs),
    ⟨c0.trans_lt dδ,show |wPlus c|<A from lt_add_of_pos_right |wPlus c| zero_lt_one⟩,
    ⟨d0.trans_lt dδ,show |wMinus d|<B from lt_add_of_pos_right |wMinus d| zero_lt_one⟩,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p,⟨ps,hr,ht⟩,rfl⟩ ⟨q,⟨qs,_,qt⟩,eq⟩
  have pq := (eR p ps).2
  have rhi : ρ (e p)<δ := by rwa [pq]
  have xp : |τ (e p)+G (ρ (e p))|≤A := by rw [←ew p ps];exact ht.le
  have xq : |τ (e p)-G (ρ (e p))|≤B := by rw [←eq,←fw q qs]; exact qt.le
  exact hδ _ (eR p ps).1 rhi _ xp xq

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_collar_separates_actual_exterior_point
#print axioms EMClassification.ConverseGlue.original_collar_separates_distinct_ends
#print axioms EMClassification.ConverseGlue.original_opposite_signed_collars_separate_near_actual_root
