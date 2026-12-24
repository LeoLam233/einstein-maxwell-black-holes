import TOD2_NORM_GAUSS_CODAZZI_R2
import TOD2_NORM_ACTUAL_RICCI_HAMILTONIAN_SLOTS
import TOD2_NORM_ACTUAL_CURVATURE_SYMMETRIES_R3

/-! Contract the true Codazzi equation on the original maximal
graph in induced normal coordinates. This supplies the genuine
Ric(n,tangent) term in the angle Laplacian. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_angle_Ricci_mixed_trace {G : Cov2} {p : SpaceTimeModel}
    (M : MetricConnectionAt G p) (near : ∀ᶠ y in 𝓝 p,MetricConnectionAt G y)
    (e : Ix4→SpaceTimeModel) (ortho : ∀ a b,chartB G p (e a) (e b)=normDFrame a b) (j : Ix3) :
    normActualHamiltonianRicci G p e 0 j.succ =
      ∑ i : Ix3,-chartB G p (e 0) (normChartCurvature G p (e i.succ) (e j.succ) (e i.succ)) := by
  have h0 : normLowerCurvature G p (e 0) (e j.succ) (e 0) (e 0)=0 := by
    have h := norm_actual_curvature_antisymm_last M near (e 0) (e j.succ) (e 0) (e 0)
    linarith only [h]
  unfold normActualHamiltonianRicci
  rw [norm_actual_frame_ricci_trace M near e ortho,Fin.sum_univ_succ,h0,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [normFrameSign]
  simp only [Fin.succ_ne_zero,ite_false,one_mul]
  have h := norm_actual_curvature_antisymm_last M near (e i.succ) (e j.succ) (e 0) (e i.succ)
  rw [h]
  unfold normLowerCurvature
  rw [M.symm]

theorem actualGraph_angle_contracted_codazzi
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel)
    (L : SpaceModel→SpaceModel→SpaceModel→SpaceModel)
    (K : SpaceModel→SpaceModel→SpaceModel→ℝ)
    (x : SpaceModel) (z : Ix3→SpaceModel) (J : Ix3)
    (M : MetricConnectionAt G (j x))
    (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (2+1) j x) (hn : DifferentiableAt ℝ n x)
    (hL : ∀ a b,DifferentiableAt ℝ (fun y=>L y a b) x)
    (hK : ∀ a b,DifferentiableAt ℝ (fun y=>K y a b) x)
    (split : ∀ᶠ y in 𝓝 x,∀ a b,immersionSecond G j y a b =
      (fderiv ℝ j y) (L y a b)+K y a b • n y)
    (orth : ∀ᶠ y in 𝓝 x,∀ u,chartB G (j y) (n y) (fderiv ℝ j y u)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (n y) (n y)= -1)
    (normalChart : ∀ i l,L x (z i) (z l)=0)
    (symm : ∀ i l,(fun y=>K y (z i) (z l)) =ᶠ[𝓝 x] fun y=>K y (z l) (z i))
    (hTrace : (∑ i : Ix3,fderiv ℝ (fun y=>K y (z i) (z i)) x (z J))=0)
    (e : Ix4→SpaceTimeModel) (he₀ : e 0=n x)
    (he : ∀ i : Ix3,e i.succ=fderiv ℝ j x (z i))
    (orthoFrame : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b) :
    (∑ i : Ix3,fderiv ℝ (fun y=>K y (z i) (z J)) x (z i)) =
      normActualHamiltonianRicci G (j x) e 0 J.succ := by
  have kZero (z₁ : SpaceModel) : K x z₁ 0=0 := by
    have hS := split.self_of_nhds z₁ 0
    have h0 : immersionSecond G j x z₁ 0=0 := by
      rw [immersionSecond_apply]
      simp
    rw [h0] at hS
    have hPair := congrArg (fun U=>chartB G (j x) (n x) U) hS
    rw [map_zero,map_add,map_smul,smul_eq_mul,orth.self_of_nhds,unit.self_of_nhds] at hPair
    linarith only [hPair]
  have hSlot (i : Ix3) :
      -chartB G (j x) (e 0) (normChartCurvature G (j x) (e i.succ) (e J.succ) (e i.succ)) =
        fderiv ℝ (fun y=>K y (z i) (z J)) x (z i)-
          fderiv ℝ (fun y=>K y (z i) (z i)) x (z J) := by
    have h := (norm_cut_gauss_and_codazzi_same_field G j n L K x (z i) (z J) (z i) (z i)
      M hj hn hL hK split orth unit).2
    change -(chartB G (j x) (n x) (normChartCurvature G (j x)
      (fderiv ℝ j x (z i)) (fderiv ℝ j x (z J)) (fderiv ℝ j x (z i)))) =
      normCutCodazziNormal L K x (z i) (z J) (z i) at h
    rw [←he₀,←he i,←he J] at h
    unfold normCutCodazziNormal at h
    rw [normalChart J i,normalChart i i,kZero,kZero,add_zero,sub_zero,
      (symm J i).fderiv_eq] at h
    exact h
  rw [actualGraph_angle_Ricci_mixed_trace M near e orthoFrame]
  simp_rw [hSlot]
  rw [Finset.sum_sub_distrib,hTrace,sub_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_angle_Ricci_mixed_trace
#print axioms EMClassification.Tod4.actualGraph_angle_contracted_codazzi