import TOD4_S1_ACTUAL_OLD_CUT_PHYSICAL_CAUSAL_CROSSING_R3
import Mathlib.Topology.Order.Compact

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A true derivative that is inward whenever a face defining
function is nonpositive prevents the same flow segment from
meeting that face again. Initial equality is allowed. -/
theorem actualS1_same_inward_flow_strict_face_sign
    (f : ℝ→ℝ) (b : ℝ) (_b0 : 0<b)
    (C : ContinuousOn f (Icc (0:ℝ) b)) (F0 : 0≤f 0)
    (P : ∀ t∈Icc (0:ℝ) b,f t≤0→∃ d>0,HasDerivAt f d t) :
    ∀ t∈Ioc (0:ℝ) b,0<f t := by
  intro t T
  by_contra! N
  have K : Icc (0:ℝ) t⊆Icc (0:ℝ) b := fun _ X=>⟨X.1,X.2.trans T.2⟩
  obtain ⟨c,cK,L⟩ := isCompact_Icc.exists_isMinOn ⟨t,⟨T.1.le,le_rfl⟩⟩ (C.mono K)
  have h (s : ℝ) (S : s∈Icc (0:ℝ) t) : f c≤f s := L S
  have existsarg : ∃ r∈Ioc (0:ℝ) t,f r≤0 ∧ ∀ s∈Icc (0:ℝ) t,f r≤f s := by
    by_cases B : 0<c
    · exact ⟨c,⟨B,cK.2⟩,(h t ⟨T.1.le,le_rfl⟩).trans N,h⟩
    · have E : c=0 := le_antisymm (le_of_not_gt B) cK.1
      refine ⟨t,⟨T.1,le_rfl⟩,N,?_⟩
      intro s S
      exact N.trans (F0.trans (E ▸ h s S))
  obtain ⟨r,R,R0,minr⟩ := existsarg
  obtain ⟨d,d0,D⟩ := P r ⟨R.1.le,R.2.trans T.2⟩ R0
  have D' : HasDerivAt (fun s=>f s-f r) d r := by
    simpa only [sub_zero] using D.sub_const (f r)
  have E := (actualS1_same_positive_derivative_pays_signed_local_crossing
    (fun s=>f s-f r) r d D' d0 (sub_self _)).1
  have A : ∀ᶠ s in 𝓝 r,0<s := Ioi_mem_nhds R.1
  have B : ∀ᶠ s in 𝓝[<] r,s<r := self_mem_nhdsWithin
  obtain ⟨s,X,Z,Y⟩ := ((A.filter_mono nhdsWithin_le_nhds).and (B.and E)).exists
  exact (sub_neg.mp Y).not_ge (minr s ⟨X.le,Z.le.trans R.2⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_inward_flow_strict_face_sign