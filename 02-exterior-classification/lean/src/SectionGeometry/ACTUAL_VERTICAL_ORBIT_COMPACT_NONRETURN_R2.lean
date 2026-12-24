import TOD4_S1_ACTUAL_ORIGINAL_VERTICAL_OPEN_SIDES_ORDER
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-! Compactness of the same original truncated cut removes long
returns of the strictly timelike local verticals. This is a closed
finite-time relation on an actual neighborhood; no stationarity
or global completeness of these auxiliary verticals is assumed. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

def actualS1VerticalFiniteRelation {M : Type*} (Φ : ℝ×M→M) (I : Set ℝ) :
    Set (M×M) := {p | ∃ t∈I,Φ (t,p.1)=p.2}

theorem actualS1_same_vertical_compact_nonreturn_persists_near_original_cut
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (Φ : ℝ×M→M) (C : Continuous Φ) (K : Set M) (Kc : IsCompact K)
    (I : Set ℝ) (Ic : IsCompact I)
    (none : ∀ t∈I,∀ a∈K,∀ b∈K,Φ (t,a)≠b) :
    ∃ U : Set M,IsOpen U ∧ K⊆U ∧
      ∀ t∈I,∀ a∈U,∀ b∈U,Φ (t,a)≠b := by
  let g : ℝ×(M×M)→M := fun p=>Φ (p.1,p.2.1)
  let h : ℝ×(M×M)→M := fun p=>p.2.2
  let N := {p : ℝ×(M×M) | g p≠h p}
  have gC : Continuous g := C.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hC : Continuous h := continuous_snd.comp continuous_snd
  have Nopen : IsOpen N := (isClosed_eq gC hC).isOpen_compl
  have H : I×ˢ(K×ˢK)⊆N := fun p P=>none p.1 P.1 p.2.1 P.2.1 p.2.2 P.2.2
  obtain ⟨T,V,_,Vo,iT,kV,TV⟩ := generalized_tube_lemma Ic (Kc.prod Kc) Nopen H
  obtain ⟨U,W,Uo,Wo,KU,KW,UW⟩ := generalized_tube_lemma Kc Kc Vo kV
  refine ⟨U∩W,Uo.inter Wo,fun x X=>⟨KU X,KW X⟩,?_⟩
  intro t T' a A b B
  have AB : (a,b)∈U×ˢW := ⟨A.1,B.2⟩
  have Q : (t,(a,b))∈T×ˢV := ⟨iT T',UW AB⟩
  exact TV Q

theorem actualS1_same_bounded_vertical_orbit_relation_is_closed
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (Φ : ℝ×M→M) (C : Continuous Φ) (I : Set ℝ) (Ic : IsCompact I) :
    IsClosed (actualS1VerticalFiniteRelation Φ I) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p P
  let g : ℝ×(M×M)→M := fun q=>Φ (q.1,q.2.1)
  let h : ℝ×(M×M)→M := fun q=>q.2.2
  let N := {q : ℝ×(M×M) | g q≠h q}
  have Nopen : IsOpen N :=
    (isClosed_eq (C.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (continuous_snd.comp continuous_snd)).isOpen_compl
  have H : I×ˢ({p}:Set (M×M))⊆N := by
    rintro ⟨t,q⟩ ⟨T,Q⟩
    obtain rfl := mem_singleton_iff.mp Q
    exact fun E=>P ⟨t,T,E⟩
  obtain ⟨T,V,_,Vo,IT,PV,TV⟩ := generalized_tube_lemma Ic isCompact_singleton Nopen H
  have P' : p∈V := PV (mem_singleton p)
  apply Filter.mem_of_superset (Vo.mem_nhds P')
  intro q Q R
  obtain ⟨s,S,E⟩ := R
  have J : (s,q)∈N := TV ⟨IT S,Q⟩
  exact J E

theorem actualS1_same_timelike_vertical_returns_are_arbitrarily_short_near_cut
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (Φ : ℝ×M→M) (C : Continuous Φ) (K : Set M) (Kc : IsCompact K)
    (R ρ : ℝ) (ρ0 : 0<ρ)
    (achronal : ∀ t∈Icc (-R) R, t≠0→∀ a∈K,∀ b∈K,Φ (t,a)≠b) :
    ∃ U : Set M,IsOpen U ∧ K⊆U ∧
      ∀ a∈U,∀ b∈U,∀ t∈Icc (-R) R,Φ (t,a)=b→|t|<ρ := by
  let I := Icc (-R) R∩{t : ℝ | ρ≤|t|}
  have Ic : IsCompact I := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨U,Uo,KU,H⟩ := actualS1_same_vertical_compact_nonreturn_persists_near_original_cut
    Φ C K Kc I Ic (fun t T=>achronal t T.1 (fun E=>by
      have A := T.2
      change ρ≤|t| at A
      rw [E,abs_zero] at A
      exact ρ0.not_ge A))
  refine ⟨U,Uo,KU,fun a A b B t T E=>?_⟩
  by_contra! J
  exact H t ⟨T,J⟩ a A b B E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_same_vertical_compact_nonreturn_persists_near_original_cut
#print axioms EMClassification.Tod4.actualS1_same_bounded_vertical_orbit_relation_is_closed
#print axioms EMClassification.Tod4.actualS1_same_timelike_vertical_returns_are_arbitrarily_short_near_cut
