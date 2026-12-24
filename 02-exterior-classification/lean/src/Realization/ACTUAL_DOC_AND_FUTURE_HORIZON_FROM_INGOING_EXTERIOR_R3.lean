import TOD2_REALIZATION_ACTUAL_NO_RETURN_FORCES_REAL_CAUSAL_CONFINEMENT_R2

/-! From physical no-return and actual two-way tail communication,
compute the original saturated DOC, not a substitute region. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 970000

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actual_ingoing_no_return_chronological_to_same_exterior
    (g:MetricField M) (v:(x:M)→TVec x) (D:Set M)
    (NR:∀p q:M,CausalPiece g v p q→q∈D→p∈D)
    {p q:M} (C:Chronological g v p q) (Q:q∈D) : p∈D := by
  have step (a b:M) (h:TimelikePiece g v a b) (B:b∈D):a∈D := by
    obtain ⟨c,c0,c1,Cc,Dc⟩:=h
    exact NR a b ⟨c,c0,c1,Cc,fun t T=>⟨(Dc t T).1,(Dc t T).2.1.le,(Dc t T).2.2⟩⟩ B
  revert Q
  induction C with
  | single P => exact step _ _ P
  | tail _ L ih => exact fun M=>ih (step _ _ L M)

theorem actual_ingoing_Doc_equals_same_exterior_from_physical_communication
    (g:MetricField M) (v:(x:M)→TVec x) (φ:StationaryFlow M) (D A:Set M)
    (NR:∀p q:M,CausalPiece g v p q→q∈D→p∈D)
    (E:A⊆D) (stay:∀t p,p∈D→φ.eval t p∈D)
    (two:∀p∈D,(∃q∈saturation φ A,Chronological g v p q)∧
      (∃q∈saturation φ A,Chronological g v q p)) :
    chronoPast g v (saturation φ A)=D∧DOC g v φ A=D := by
  have sat : saturation φ A⊆D := by
    rintro x ⟨t,y,Y,H⟩
    exact H ▸ stay t y (E Y)
  have past : chronoPast g v (saturation φ A)=D := by
    ext x
    constructor
    · rintro ⟨y,Y,C⟩
      exact actual_ingoing_no_return_chronological_to_same_exterior g v D NR C (sat Y)
    · exact fun X=>(two x X).1
  refine ⟨past,?_⟩
  unfold DOC
  rw [past]
  exact inter_eq_left.mpr (fun x X=>(two x X).2)

omit [ChartedSpace SpaceTimeModel M] in
theorem actual_ingoing_frontier_is_same_zero_radius
    (D:Set M) (s:M→ℝ) (S:Continuous s)
    (read:∀x,x∈D↔0<s x) (approach:∀x,s x=0→x∈closure D) :
    frontier D={x|s x=0} := by
  have Eq : D={x|0<s x}:=Set.ext read
  have op : IsOpen D := Eq.symm ▸ isOpen_lt continuous_const S
  have cl : closure D⊆{x|0≤s x} :=
    closure_minimal (fun x X=>((read x).mp X).le) (isClosed_le continuous_const S)
  rw [frontier,op.interior_eq]
  ext x
  constructor
  · rintro ⟨X,N⟩
    exact le_antisymm (not_lt.mp (fun J=>N ((read x).mpr J))) (cl X)
  · intro Z
    change s x=0 at Z
    exact ⟨approach x Z,fun H=>by
      have P:0<s x:=(read x).mp H
      rw [Z] at P
      exact (lt_irrefl (0:ℝ)) P⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_ingoing_no_return_chronological_to_same_exterior
#print axioms EMClassification.ConverseGlue.actual_ingoing_Doc_equals_same_exterior_from_physical_communication
#print axioms EMClassification.ConverseGlue.actual_ingoing_frontier_is_same_zero_radius
