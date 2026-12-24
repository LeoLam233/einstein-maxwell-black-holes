import TOD4_TOD5_S1_ACTUAL_ONE_AND_THE_SAME_SINH_DEFORMATION_PARAMETER_WORKS_IN_EVERY_TRUE_RECEIVING_ROOM_R2
namespace EMClassification.Tod4
open Set Function Filter Topology Metric
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 3900000 in
/-- The local prices obtained on different real receiving charts
can differ. Restricting to the finite actual atlas gives a single
strictly positive lower price and a single finite upper price.
The particular compact families remain unchanged. -/
theorem actualS1_finitely_many_actual_deformation_rooms_pay_one_positive_lower_and_one_finite_upper_price
    {I : Type*} (A : Finset I) (c k d L B T : I→ℝ)
    (pc : ∀ i∈A,0<c i) (pk : ∀ i∈A,0<k i) (pd : ∀ i∈A,0<d i) :
    ∃ a>0,∃ b>0,∀ i∈A,a≤c i∧a≤k i∧a≤d i∧L i≤b∧B i≤b∧T i≤b := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨1,zero_lt_one,1,zero_lt_one,by simp⟩
  | @insert i A inA ih =>
    obtain ⟨a,a₀,b,b₀,priced⟩ := ih (fun j J=>pc j (Finset.mem_insert_of_mem J))
      (fun j J=>pk j (Finset.mem_insert_of_mem J)) (fun j J=>pd j (Finset.mem_insert_of_mem J))
    let a' := min a (min (c i) (min (k i) (d i)))
    let b' := max b (max (L i) (max (B i) (T i)))
    have a'₀ : 0<a' := lt_min a₀ (lt_min (pc i (Finset.mem_insert_self i A))
      (lt_min (pk i (Finset.mem_insert_self i A)) (pd i (Finset.mem_insert_self i A))))
    have b'₀ : 0<b' := b₀.trans_le (le_max_left _ _)
    refine ⟨a',a'₀,b',b'₀,?_⟩
    intro j J
    rcases Finset.mem_insert.mp J with S|J
    · subst j
      have a'm : a'≤min (c i) (min (k i) (d i)) := min_le_right _ _
      have a'm' := a'm.trans (min_le_right _ _)
      have b'm : max (L i) (max (B i) (T i))≤b' := le_max_right _ _
      have b'm' := (le_max_right (L i) (max (B i) (T i))).trans b'm
      exact ⟨a'm.trans (min_le_left _ _),a'm'.trans (min_le_left _ _),a'm'.trans (min_le_right _ _),
        (le_max_left _ _).trans b'm,(le_max_left _ _).trans b'm',(le_max_right _ _).trans b'm'⟩
    · have la : a'≤a := min_le_left _ _
      have ub : b≤b' := le_max_left _ _
      obtain ⟨C,K,D,L',B',T'⟩ := priced j J
      exact ⟨la.trans C,la.trans K,la.trans D,L'.trans ub,B'.trans ub,T'.trans ub⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finitely_many_actual_deformation_rooms_pay_one_positive_lower_and_one_finite_upper_price
