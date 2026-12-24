import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! C30R L1993–L2010 and L2032–L2035. A genuine translated
edge positions map gives an open full affine-line atlas; its same
renormalized stationary time has full range and compact bands. -/
namespace EMClassification.WedgeEdge
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem original_one_sheet_actual_affine_line_atlas_open
    {Y:Type*} [TopologicalSpace Y] (ℓ:ℝ×Y→ℝ) (L:Continuous ℓ)
    (A:ℝ) (order:∀ (s t:ℝ) (y:Y),A<t-s→ℓ (s,y)<ℓ (t,y)) :
    IsOpen {p:ℝ×Y|∃ t:ℝ,ℓ (t,p.2)=p.1} := by
  let B := max 1 (A+1)
  have BA : A<B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have B0 : 0<B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨r,y⟩ ⟨t,ht⟩
  let V : Set (ℝ×Y) := {p|ℓ (t-B,p.2)<p.1 ∧ p.1<ℓ (t+B,p.2)}
  have Vopen : IsOpen V :=
    (isOpen_lt (L.comp (continuous_const.prodMk continuous_snd)) continuous_fst).inter
      (isOpen_lt continuous_fst (L.comp (continuous_const.prodMk continuous_snd)))
  have pV : (r,y)∈V := by
    change ℓ (t-B,y)<r ∧ r<ℓ (t+B,y)
    change ℓ (t,y)=r at ht
    rw [← ht]
    exact ⟨order _ _ y (by linarith only [BA]),order _ _ y (by linarith only [BA])⟩
  have N : V∈𝓝 (r,y) := Vopen.mem_nhds pV
  refine Filter.mem_of_superset N ?_
  rintro ⟨s,z⟩ ⟨P,Q⟩
  have le : t-B≤t+B := by linarith only [B0]
  have K : Continuous (fun a:ℝ=>ℓ (a,z)) := L.comp (continuous_id.prodMk continuous_const)
  have image := intermediate_value_Icc le K.continuousOn
  obtain ⟨u,_,eq⟩ := image (show s∈Icc (ℓ (t-B,z)) (ℓ (t+B,z)) from ⟨P.le,Q.le⟩)
  exact ⟨u,eq⟩

theorem original_one_sheet_actual_time_fills_every_affine_line
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a:ℝ×Y→X) (u:X→ℝ) (C:Continuous a) (U:Continuous u) (B:ℝ) (B0:0≤B)
    (read:∀ t:ℝ,∀ y:Y,|u (a (t,y))-t|≤B) :
    ∀ y:Y,Surjective (fun t:ℝ=>u (a (t,y))) := by
  intro y v
  let S := v-B-1
  let T := v+B+1
  have K : Continuous (fun t:ℝ=>u (a (t,y))) :=
    U.comp (C.comp (continuous_id.prodMk continuous_const))
  have left := (abs_le.mp (read S y)).2
  have right := (abs_le.mp (read T y)).1
  have st : S≤T := by dsimp [S,T]; linarith
  have H : v∈Icc (u (a (S,y))) (u (a (T,y))) := by
    constructor <;> dsimp [S,T] at * <;> linarith
  obtain ⟨s,_,eq⟩ := intermediate_value_Icc st K.continuousOn H
  exact ⟨s,eq⟩

theorem original_one_sheet_actual_closed_time_bands_compact
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (a:ℝ×Y→X) (u:X→ℝ) (C:Continuous a) (U:Continuous u)
    (covers:Surjective a) (B lo hi:ℝ)
    (read:∀ t:ℝ,∀ y:Y,|u (a (t,y))-t|≤B) :
    IsCompact (u ⁻¹' Icc lo hi) := by
  let K := Icc (lo-B) (hi+B) ×ˢ (univ:Set Y)
  have Kc : IsCompact K := isCompact_Icc.prod isCompact_univ
  apply (Kc.image C).of_isClosed_subset (isClosed_Icc.preimage U)
  intro p hp
  obtain ⟨⟨t,y⟩,rfl⟩ := covers p
  have H : lo≤u (a (t,y)) ∧ u (a (t,y))≤hi := hp
  have R := abs_le.mp (read t y)
  refine ⟨(t,y),⟨⟨?_,?_⟩,mem_univ _⟩,rfl⟩ <;> linarith only [H.1,H.2,R.1,R.2]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_one_sheet_actual_affine_line_atlas_open
#print axioms EMClassification.WedgeEdge.original_one_sheet_actual_time_fills_every_affine_line
#print axioms EMClassification.WedgeEdge.original_one_sheet_actual_closed_time_bands_compact
