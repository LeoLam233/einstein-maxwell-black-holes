import TOD2_REALIZATION_ACTUAL_CO_FINAL_COMPONENTS_EXACT_END_EQUIV_R4
import TOD2_REALIZATION_ACTUAL_SEPARATED_OPEN_LABELS_ARE_COMPONENTS

/-! The two cofinal sides of the actual complete straight cylinder.
Components and compact subsets are the literal ones of the cylinder. -/
namespace EMClassification.ConverseGlue
open Set Function Metric Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1120000
variable {C:Type*} [TopologicalSpace C] [CompactSpace C] [ConnectedSpace C]

def actualRealCylinderCore (C:Type*) [TopologicalSpace C] (n:ℕ) : Set (ℝ×C) :=
  (Icc (-((n:ℝ)+1)) ((n:ℝ)+1)).prod univ

def actualRealCylinderTail (C:Type*) [TopologicalSpace C] (n:ℕ) : Bool→Set (ℝ×C)
  | false => (Iio (-((n:ℝ)+1))).prod univ
  | true => (Ioi ((n:ℝ)+1)).prod univ

theorem actual_complete_real_cylinder_has_two_literal_ends (C:Type*)
    [TopologicalSpace C] [CompactSpace C] [ConnectedSpace C] :
    ∃ E:Bool≃TopologicalEnd (ℝ×C),
      ∀b n,(E b).side ⟨actualRealCylinderCore C n,
        isCompact_Icc.prod (isCompact_univ:IsCompact (univ:Set C))⟩=actualRealCylinderTail C n b := by
  let K : ℕ→{A:Set (ℝ×C) // IsCompact A}:=fun n=>
    ⟨actualRealCylinderCore C n,isCompact_Icc.prod (isCompact_univ:IsCompact (univ:Set C))⟩
  let T:=actualRealCylinderTail C
  have mono (n m:ℕ) (N:n≤m):(K n).val⊆(K m).val := by
    intro x X
    have A : (n:ℝ)≤(m:ℝ):=Nat.cast_le.mpr N
    refine ⟨⟨?_,?_⟩,mem_univ _⟩
    · have q : -((n:ℝ)+1)≤x.1:=X.1.1
      linarith only [q,A]
    · have q : x.1≤(n:ℝ)+1:=X.1.2
      linarith only [q,A]
  have cof (V:{A:Set (ℝ×C) // IsCompact A}):∃n,V.val⊆(K n).val := by
    have X : Continuous (fun x:ℝ×C=>|x.1|):=continuous_fst.abs
    obtain ⟨B,H⟩:=V.property.bddAbove_image X.continuousOn
    obtain ⟨n,N⟩:=exists_nat_gt B
    refine ⟨n,fun x X=>⟨?_,mem_univ _⟩⟩
    have q : |x.1|≤B:=H (mem_image_of_mem _ X)
    exact (abs_le.mp (q.trans (by linarith only [N] : B≤(n:ℝ)+1)))
  have nest (b:Bool):Antitone (fun n=>T n b) := by
    intro n m H x X
    have A : (n:ℝ)≤(m:ℝ):=Nat.cast_le.mpr H
    cases b
    · have Q:x.1< -((m:ℝ)+1):=X.1
      exact ⟨(show x.1< -((n:ℝ)+1) by linarith only [A,Q]),mem_univ _⟩
    · have Q:(m:ℝ)+1<x.1:=X.1
      exact ⟨(show (n:ℝ)+1<x.1 by linarith only [A,Q]),mem_univ _⟩
  have sub (n:ℕ) (b:Bool):T n b⊆(K n).valᶜ := by
    intro x X Kx
    cases b
    · exact (not_lt_of_ge Kx.1.1) X.1
    · exact (not_lt_of_ge Kx.1.2) X.1
  have cover (n:ℕ) (x:ℝ×C) (H:x∈(K n).valᶜ):∃b,x∈T n b := by
    by_cases V:x.1< -((n:ℝ)+1)
    · exact ⟨false,V,mem_univ _⟩
    · by_cases R:(n:ℝ)+1<x.1
      · exact ⟨true,R,mem_univ _⟩
      · exact (H ⟨⟨not_lt.mp V,not_lt.mp R⟩,mem_univ _⟩).elim
  have dis (n:ℕ) (b c:Bool) (N:b≠c):Disjoint (T n b) (T n c) := by
    apply Set.disjoint_left.mpr
    intro x X Y
    have n0:0≤(n:ℝ):=Nat.cast_nonneg _
    cases b <;> cases c
    · exact N rfl
    · have A:x.1< -((n:ℝ)+1):=X.1
      have B:(n:ℝ)+1<x.1:=Y.1
      linarith only [n0,A,B]
    · have A:x.1< -((n:ℝ)+1):=Y.1
      have B:(n:ℝ)+1<x.1:=X.1
      linarith only [n0,A,B]
    · exact N rfl
  have main (n:ℕ) := actual_disjoint_open_preconnected_labels_are_components
    (K n).valᶜ (T n)
    (fun b=>by cases b; exact isOpen_Iio.prod isOpen_univ; exact isOpen_Ioi.prod isOpen_univ)
    (fun b=>by cases b; exact isPreconnected_Iio.prod isPreconnected_univ; exact isPreconnected_Ioi.prod isPreconnected_univ)
    (fun b=>by
      let z : C:=Classical.choice (show Nonempty C from inferInstance)
      cases b
      · exact ⟨(-((n:ℝ)+2),z),(show -((n:ℝ)+2)< -((n:ℝ)+1) by linarith),mem_univ _⟩
      · exact ⟨((n:ℝ)+2,z),(show (n:ℝ)+1<(n:ℝ)+2 by linarith),mem_univ _⟩)
    (sub n) (cover n) (dis n)
  exact actual_native_marked_cofinal_components_are_exactly_all_original_ends K mono cof T nest main cover dis

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_complete_real_cylinder_has_two_literal_ends
