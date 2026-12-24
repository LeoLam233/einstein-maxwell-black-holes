import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_JET_CONVERGENCE_R3
import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_P_DERIVATIVE_R3

/-! A differentiated affine row is a genuine F(x,z,p) with
the original A in every p-column; the z slot is deliberately
unused, rather than introducing a new solution coefficient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphLocalAffineJetFlux
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (i : Ix3) (J : ActualGraphFullJet) : ℝ :=
  (∑ j : Ix3,A J.1 i j*J.2.2 j)+C i J.1

theorem actualGraph_original_affine_jet_reads
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (i : Ix3) (x : SpaceModel) :
    actualGraphLocalAffineJetFlux A C i (actualGraphFullJetDisplay u x)=actualGraphOriginalAffineRow A C u i x := by
  rw [←actualGraphJet_original_slope_slots]
  rfl

theorem actualGraph_original_affine_jet_regular
    (O : Set SpaceModel) (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (n : WithTop ENat) (a : ∀ i j,ContDiffOn ℝ n (fun x=>A x i j) O)
    (c : ∀ i,ContDiffOn ℝ n (C i) O) (i : Ix3) :
    ContDiffOn ℝ n (actualGraphLocalAffineJetFlux A C i) ((fun J : ActualGraphFullJet=>J.1)⁻¹' O) := by
  let S := (fun J : ActualGraphFullJet=>J.1)⁻¹' O
  have Z (j : Ix3) : ContDiff ℝ n (fun J : ActualGraphFullJet=>J.2.2 j) :=
    (show SpaceModel →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) j).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have P (j : Ix3) : ContDiffOn ℝ n (fun J : ActualGraphFullJet=>A J.1 i j*J.2.2 j) S :=
    ((a i j).comp contDiffOn_fst (fun _ hx=>hx)).mul (Z j).contDiffOn
  have C₀ : ContDiffOn ℝ n (fun J : ActualGraphFullJet=>C i J.1) S :=
    (c i).comp contDiffOn_fst (fun _ hx=>hx)
  have e : actualGraphLocalAffineJetFlux A C i=(fun J=>A J.1 i 0*J.2.2 0+
      (A J.1 i 1*J.2.2 1+(A J.1 i 2*J.2.2 2+C i J.1))) := by
    funext J
    unfold actualGraphLocalAffineJetFlux
    rw [Fin.sum_univ_three]
    ring
  rw [e]
  exact (P 0).add ((P 1).add ((P 2).add C₀))

theorem actualGraph_original_affine_jet_exact_p_columns
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ) (i j : Ix3)
    (J : ActualGraphFullJet) (h : DifferentiableAt ℝ (actualGraphLocalAffineJetFlux A C i) J) :
    fderiv ℝ (actualGraphLocalAffineJetFlux A C i) J (0,0,endUnitAxis j)=A J.1 i j := by
  let v : ActualGraphFullJet := (0,0,endUnitAxis j)
  let f := actualGraphLocalAffineJetFlux A C i
  let M : ℝ→L[ℝ]ActualGraphFullJet := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have d : HasDerivAt (fun t : ℝ=>J+t • v) v 0 := by
    have u := (M.hasFDerivAt (x:=(0:ℝ))).const_add J
    simpa only [M,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using u.hasDerivAt
  have e : J+(0:ℝ) • v=J := by simp
  have q := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm
  have H (t : ℝ) : f (J+t • v)=f J+t*A J.1 i j := by
    have l : (J+t • v).1=J.1 := by simp [v]
    have r : (J+t • v).2.2=J.2.2+t • endUnitAxis j := rfl
    unfold f actualGraphLocalAffineJetFlux
    rw [l,r]
    have d₀ (k : Ix3) : A J.1 i k*(J.2.2+t • endUnitAxis j) k=
        A J.1 i k*J.2.2 k+t*(A J.1 i k*endUnitAxis j k) := by
      change A J.1 i k*(J.2.2 k+t*endUnitAxis j k)=_
      ring
    simp_rw [d₀,Finset.sum_add_distrib,←Finset.mul_sum]
    have E : (∑ k : Ix3,A J.1 i k*endUnitAxis j k)=A J.1 i j := by
      rw [Finset.sum_eq_single j]
      · simp [endUnitAxis]
      · intro k _ hk
        simp [endUnitAxis,Ne.symm hk]
      · simp
    rw [E]
    ring
  have h₂ : HasDerivAt (fun t : ℝ=>f (J+t • v)) (A J.1 i j) 0 := by
    rw [funext H]
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (A J.1 i j)).const_add (f J)
  exact q.unique h₂

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_affine_jet_reads
#print axioms EMClassification.Tod4.actualGraph_original_affine_jet_regular
#print axioms EMClassification.Tod4.actualGraph_original_affine_jet_exact_p_columns
