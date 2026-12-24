import C30RSeatSpin.OriginalPhysicalAnActualNativeLinkCycleOrdersEachTrueLabelAndEachWholeEdgeExactlyOnceR4
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Exact unit edge intervals with only endpoint identifications. The
real phase has no discarded last edge: its upper endpoint is the
specified first angle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology
open scoped Topology unitInterval
noncomputable section
set_option autoImplicit false
open ActualOriginalAngularFiniteSimplicialRealization

def actualNativeCyclePhase {n : ℕ} (p : Fin n×unitInterval) : AddCircle (n:ℝ) :=
  ((p.1.val:ℝ)+(p.2.val:ℝ):ℝ)

def ActualNativeCycleSameEndpoint {n : ℕ} (p q : Fin n×unitInterval) : Prop :=
  p.2.val=1 ∧ q.2.val=0 ∧ actualNativeCycleNext p.1=q.1

theorem actual_native_closed_cycle_phase_is_continuous (n : ℕ) :
    Continuous (actualNativeCyclePhase (n:=n)) := by
  let g (p : Fin n×unitInterval) : ℝ := (p.1.val:ℝ)+p.2.val
  have d : Continuous (fun i : Fin n=>(i.val:ℝ)) := continuous_of_discreteTopology
  exact (AddCircle.continuous_mk' (n:ℝ)).comp ((d.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))

theorem actual_native_closed_cycle_phase_covers_every_point_of_the_real_circle
    (n : ℕ) (hn : 0<n) : Surjective (actualNativeCyclePhase (n:=n)) := by
  letI : Fact (0<(n:ℝ)) := ⟨by exact_mod_cast hn⟩
  intro a
  let x := AddCircle.equivIco (n:ℝ) (0:ℝ) a
  have non : 0≤x.val := x.property.1
  have up : x.val<(n:ℝ) := by simpa only [zero_add] using x.property.2
  let i := ⌊x.val⌋₊
  have lo : (i:ℝ)≤x.val := Nat.floor_le non
  have hi : x.val<(i:ℝ)+1 := Nat.lt_floor_add_one _
  have bound : i<n := by exact_mod_cast (lo.trans_lt up)
  let p : Fin n×unitInterval :=
    (⟨i,bound⟩,⟨x.val-(i:ℝ),by linarith only [lo],by linarith only [hi]⟩)
  refine ⟨p,?_⟩
  change (((i:ℝ)+(x.val-(i:ℝ)) : ℝ) : AddCircle (n:ℝ))=a
  rw [show (i:ℝ)+(x.val-(i:ℝ))=x.val by ring]
  exact AddCircle.coe_equivIco

private theorem actual_native_final_index_phase_ends_at_one
    {n : ℕ} (p : Fin n×unitInterval) (h : (p.1.val:ℝ)+p.2.val=(n:ℝ)) :
    p.1.val+1=n ∧ p.2.val=1 := by
  have k : (p.1.val:ℝ)+1≤(n:ℝ) := by
    exact_mod_cast p.1.isLt
  have r := p.2.property.2
  have id : (p.1.val:ℝ)+1=(n:ℝ) := by linarith only [h,k,r]
  exact ⟨by exact_mod_cast id,by linarith only [h,id]⟩

private theorem actual_native_initial_index_phase_begins_at_zero
    {n : ℕ} (p : Fin n×unitInterval) (h : (p.1.val:ℝ)+p.2.val=0) :
    p.1.val=0 ∧ p.2.val=0 := by
  have l : 0≤(p.1.val:ℝ) := Nat.cast_nonneg _
  have r := p.2.property.1
  exact ⟨by exact_mod_cast (show (p.1.val:ℝ)=0 by linarith only [l,r,h]),
      by linarith only [l,r,h]⟩

private theorem two_consecutive_native_real_cell_parameters_coincide_only_at_their_written_endpoint
    {n : ℕ} (p q : Fin n×unitInterval)
    (h : (p.1.val:ℝ)+p.2.val=(q.1.val:ℝ)+q.2.val)
    (lt : p.1.val<q.1.val) : ActualNativeCycleSameEndpoint p q := by
  have k : (p.1.val:ℝ)+1≤(q.1.val:ℝ) := by exact_mod_cast lt
  have pl := p.2.property.2
  have ql := q.2.property.1
  have id : (p.1.val:ℝ)+1=(q.1.val:ℝ) := by linarith only [k,pl,ql,h]
  have count : p.1.val+1=q.1.val := by exact_mod_cast id
  refine ⟨by linarith only [pl,ql,h,id],by linarith only [pl,ql,h,id],Fin.ext ?_⟩
  change (p.1.val+1)%n=q.1.val
  rw [count,Nat.mod_eq_of_lt q.1.isLt]

private theorem same_endpoint_gives_one_native_circle_phase
    {n : ℕ} {p q : Fin n×unitInterval} (h : ActualNativeCycleSameEndpoint p q) :
    actualNativeCyclePhase p=actualNativeCyclePhase q := by
  obtain ⟨one,zero,eq⟩ := h
  unfold actualNativeCyclePhase
  rw [one,zero,add_zero]
  have read : (p.1.val+1)%n=q.1.val := congrArg Fin.val eq
  by_cases up : p.1.val+1<n
  · rw [Nat.mod_eq_of_lt up] at read
    have r : (p.1.val:ℝ)+1=(q.1.val:ℝ) := by exact_mod_cast read
    rw [r]
  · have h : p.1.val+1=n := by have l := p.1.isLt; omega
    rw [h,Nat.mod_self] at read
    have r : (p.1.val:ℝ)+1=(n:ℝ) := by exact_mod_cast h
    rw [r,←read,Nat.cast_zero,AddCircle.coe_period,AddCircle.coe_zero]

theorem actual_native_unit_edges_agree_on_the_circle_exactly_at_equal_parameters_or_at_their_intended_shared_endpoint
    {n : ℕ} (hn : 0<n) (p q : Fin n×unitInterval) :
    actualNativeCyclePhase p=actualNativeCyclePhase q ↔
      p=q ∨ ActualNativeCycleSameEndpoint p q ∨ ActualNativeCycleSameEndpoint q p := by
  letI : Fact (0<(n:ℝ)) := ⟨by exact_mod_cast hn⟩
  have interval (w : Fin n×unitInterval) :
      (w.1.val:ℝ)+w.2.val∈Icc (0:ℝ) (n:ℝ) := by
    have kn : (w.1.val:ℝ)+1≤(n:ℝ) := by exact_mod_cast w.1.isLt
    exact ⟨add_nonneg (Nat.cast_nonneg _) w.2.property.1,by linarith only [kn,w.2.property.2]⟩
  let t := (p.1.val:ℝ)+p.2.val
  let s := (q.1.val:ℝ)+q.2.val
  have leT : t∈Icc (0:ℝ) (n:ℝ) := interval p
  have leS : s∈Icc (0:ℝ) (n:ℝ) := interval q
  have physical (e : t=s) : p=q ∨ ActualNativeCycleSameEndpoint p q ∨ ActualNativeCycleSameEndpoint q p := by
    rcases lt_trichotomy p.1.val q.1.val with l|equal|r
    · exact Or.inr (Or.inl (two_consecutive_native_real_cell_parameters_coincide_only_at_their_written_endpoint p q e l))
    · apply Or.inl
      apply Prod.ext (Fin.ext equal)
      apply Subtype.ext
      have m : (p.1.val:ℝ)=(q.1.val:ℝ) := congrArg (fun z : ℕ => (z:ℝ)) equal
      change (p.1.val:ℝ)+p.2.val=(q.1.val:ℝ)+q.2.val at e
      linarith only [m,e]
    · exact Or.inr (Or.inr (two_consecutive_native_real_cell_parameters_coincide_only_at_their_written_endpoint q p e.symm r))
  have wrapAt (x y : Fin n×unitInterval) (tx : (x.1.val:ℝ)+x.2.val=(n:ℝ))
      (sy : (y.1.val:ℝ)+y.2.val=0) : ActualNativeCycleSameEndpoint x y := by
    obtain ⟨n0,x1⟩ := actual_native_final_index_phase_ends_at_one x tx
    obtain ⟨y0,y1⟩ := actual_native_initial_index_phase_begins_at_zero y sy
    refine ⟨x1,y1,Fin.ext ?_⟩
    change (x.1.val+1)%n=y.1.val
    rw [n0,Nat.mod_self,y0]
  refine ⟨?_,?_⟩
  · change (t:AddCircle (n:ℝ))=s → _
    intro h
    by_cases ht : t=(n:ℝ) <;> by_cases hs : s=(n:ℝ)
    · exact physical (ht.trans hs.symm)
    · have h0 : (s:AddCircle (n:ℝ))=(0:ℝ) := by
        rw [ht,AddCircle.coe_period] at h
        simpa only [AddCircle.coe_zero] using h.symm
      have hsI : s∈Ico (0:ℝ) (0+(n:ℝ)) := ⟨leS.1,by simpa only [zero_add] using lt_of_le_of_ne leS.2 hs⟩
      have hz : (0:ℝ)∈Ico (0:ℝ) (0+(n:ℝ)) := ⟨le_rfl,by simpa only [zero_add] using (Fact.out : 0<(n:ℝ))⟩
      exact Or.inr (Or.inl (wrapAt p q ht ((AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hz).1 h0)))
    · have h0 : (t:AddCircle (n:ℝ))=(0:ℝ) := by
        rw [hs,AddCircle.coe_period] at h
        simpa only [AddCircle.coe_zero] using h
      have htI : t∈Ico (0:ℝ) (0+(n:ℝ)) := ⟨leT.1,by simpa only [zero_add] using lt_of_le_of_ne leT.2 ht⟩
      have hz : (0:ℝ)∈Ico (0:ℝ) (0+(n:ℝ)) := ⟨le_rfl,by simpa only [zero_add] using (Fact.out : 0<(n:ℝ))⟩
      exact Or.inr (Or.inr (wrapAt q p hs ((AddCircle.coe_eq_coe_iff_of_mem_Ico htI hz).1 h0)))
    · have htI : t∈Ico (0:ℝ) (0+(n:ℝ)) := ⟨leT.1,by simpa only [zero_add] using lt_of_le_of_ne leT.2 ht⟩
      have hsI : s∈Ico (0:ℝ) (0+(n:ℝ)) := ⟨leS.1,by simpa only [zero_add] using lt_of_le_of_ne leS.2 hs⟩
      exact physical ((AddCircle.coe_eq_coe_iff_of_mem_Ico htI hsI).1 h)
  · rintro (rfl|h|h)
    · rfl
    · exact same_endpoint_gives_one_native_circle_phase h
    · exact (same_endpoint_gives_one_native_circle_phase h).symm

#print axioms actual_native_closed_cycle_phase_covers_every_point_of_the_real_circle
#print axioms actual_native_unit_edges_agree_on_the_circle_exactly_at_equal_parameters_or_at_their_intended_shared_endpoint
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
