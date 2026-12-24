import TOD4_HORIZONTAL_SAME_FIELD_CURVATURE_OUT
import TOD2_NORM_ACTUAL_RICCI_HAMILTONIAN_SLOTS
import TOD2_NORM_HAMILTONIAN_TRACE_R2
import TOD2_NORM_ACTUAL_STRESS_PULLBACK_R3

/-! The actual horizontal frame need not come from an integral
hypersurface. Its spatial curvature trace follows from the same
ambient Einstein equation with the two transformed Maxwell fields. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

theorem actualHorizontal_spatial_curvature_two_Ricci
    {G : Cov2} {x : SpaceTimeModel} (M : MetricConnectionAt G x)
    (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (e : Ix4→SpaceTimeModel) (ortho : ∀ a b,chartB G x (e a) (e b)=normDFrame a b)
    (st : -(normActualHamiltonianRicci G x e 0 0)+
      ∑ i : Ix3,normActualHamiltonianRicci G x e i.succ i.succ=0) :
    (∑ i : Ix3,∑ j : Ix3,chartB G x (normChartCurvature G x (e i.succ) (e j.succ)
      (e j.succ)) (e i.succ))=2*normActualHamiltonianRicci G x e 0 0 := by
  let R := normActualHamiltonianCurvature G x e
  let Ric := normActualHamiltonianRicci G x e
  let Rₕ := fun i j : Ix3=>R i.succ j.succ i.succ j.succ
  have ga (i j : Ix3) : R i.succ j.succ i.succ j.succ=
      Rₕ i j+(0:ℝ)*0-0*0 := by simp [Rₕ]
  have T := norm_cut_hamiltonian_trace_from_gauss R Ric (fun _ _=>0) Rₕ
    (norm_actual_hamiltonian_ricci_diagonal M near e ortho)
    (norm_actual_hamiltonian_curvature_0000 G x e)
    (norm_actual_hamiltonian_curvature_exchange M near e) st (fun _ _=>rfl) ga
  simpa [R,Ric,Rₕ,normActualHamiltonianCurvature,normLowerCurvature] using T.symm

theorem actualHorizontal_two_field_Einstein_normal_trace
    {G F₀ F₁ : Cov2} {x : SpaceTimeModel} (e : Ix4→SpaceTimeModel)
    (ortho : ∀ a b,chartB G x (e a) (e b)=normDFrame a b)
    (eq : ∀ a b,ricci G x a b=2*emStress G F₀ x a b+2*emStress G F₁ x a b)
    (alt₀ : ∀ a b,F₀ x a b= -F₀ x b a) (alt₁ : ∀ a b,F₁ x a b= -F₁ x b a) :
    let Ric := normActualHamiltonianRicci G x e
    let F (s : Fin 2) := if s=0 then F₀ else F₁
    let Q (s : Fin 2) := normFramePullMat (normFrameRows e) (F s x)
    (-(Ric 0 0)+(∑ i : Ix3,Ric i.succ i.succ)=0) ∧
      2*Ric 0 0=(∑ i : Ix4,∑ j : Ix4,(Q 0 i j)^2)+(∑ i : Ix4,∑ j : Ix4,(Q 1 i j)^2) := by
  let P := normFrameRows e
  let Ric := normActualHamiltonianRicci G x e
  let B₀ : Cov2 := fun _=>normFramePullMat P (F₀ x)
  let B₁ : Cov2 := fun _=>normFramePullMat P (F₁ x)
  have g := norm_frame_gram_from_actual_ortho G x e ortho
  have S : Matrix.of (ricci G x)=(2:ℝ) • Matrix.of (emStress G F₀ x)+
      (2:ℝ) • Matrix.of (emStress G F₁ x) := by
    ext u v
    exact eq u v
  have lh (A B : FrameMat) :
      normFramePullMat P ((2:ℝ) • A+(2:ℝ) • B)=
        (2:ℝ) • normFramePullMat P A+(2:ℝ) • normFramePullMat P B := by
    unfold normFramePullMat
    rw [Matrix.mul_add,Matrix.add_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul]
  have hRic (i j : Ix4) : Ric i j=2*emStress normFlatFrame B₀ x i j+2*emStress normFlatFrame B₁ x i j := by
    change normFramePullMat P (Matrix.of (ricci G x)) i j=_
    rw [S,lh,norm_actual_maxwell_stress_same_physical_frame G F₀ x P g,
      norm_actual_maxwell_stress_same_physical_frame G F₁ x P g]
    rfl
  have hB₀ : ∀ i j,B₀ x i j= -B₀ x j i := norm_actual_Faraday_frame_alt P (F₀ x) alt₀
  have hB₁ : ∀ i j,B₁ x i j= -B₁ x j i := norm_actual_Faraday_frame_alt P (F₁ x) alt₁
  have Q₀ := norm_flat_stress_trace_zero B₀ x
  have Q₁ := norm_flat_stress_trace_zero B₁ x
  rw [Fin.sum_univ_succ] at Q₀ Q₁
  simp only [normFrameSign,Fin.succ_ne_zero,ite_false,ite_true,one_mul,neg_one_mul] at Q₀ Q₁
  dsimp only
  simp only [ite_true,show (1:Fin 2)≠0 by decide,ite_false]
  change (-(Ric 0 0)+(∑ i : Ix3,Ric i.succ i.succ)=0) ∧
    2*Ric 0 0=normFrameSquare B₀ x+normFrameSquare B₁ x
  refine ⟨?_,?_⟩
  · simp only [hRic,Finset.sum_add_distrib,←Finset.mul_sum]
    linarith only [Q₀,Q₁]
  · rw [hRic,norm_flat_stress_energy B₀ x hB₀,norm_flat_stress_energy B₁ x hB₁]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_spatial_curvature_two_Ricci
#print axioms EMClassification.Tod4.actualHorizontal_two_field_Einstein_normal_trace