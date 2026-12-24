import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5


import TOD2_NORM_MAXWELL_COMPONENT_STRESS_R2

/-! The original initial-cut Maxwell estimate uses the actual
Einstein equation in the physical normal frame. Gauss fixes the
signs in the spatial scalar contraction before the true Maxwell
energy is used; all fields share one physical (g,F). -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 5300000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_actual_Einstein_frame_stress {G FF : Cov2} {x : F} (e : Ix4→F)
    (eq : EinsteinMaxwellAt G FF x)
    (ortho : ∀i j,chartB G x (e i) (e j)=normDFrame i j) :
    let P := normFrameRows e
    let B : Cov2 := fun _=>normFramePullMat P (FF x)
    ∀i j,normFramePullMat P (Matrix.of (ricci G x)) i j=
      2*emStress normFlatFrame B x i j := by
  intro P B i j
  have g := norm_frame_gram_from_actual_ortho G x e ortho
  have S : Matrix.of (ricci G x)= (2:ℝ) • Matrix.of (emStress G FF x) := by
    ext u v
    exact eq.1 u v
  have A (D : FrameMat) : normFramePullMat P ((2:ℝ) • D)=(2:ℝ) • normFramePullMat P D := by
    unfold normFramePullMat
    rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [S,A,norm_actual_maxwell_stress_same_physical_frame G FF x P g]
  rfl

theorem norm_actual_Faraday_frame_alt (P : FrameMat) (FFm : FrameMat) (alt : ∀i j,FFm i j= -FFm j i) :
    ∀i j,normFramePullMat P FFm i j= -normFramePullMat P FFm j i := by
  have f : FFm.transpose= -FFm := by ext i j; exact alt j i
  have H : (normFramePullMat P FFm).transpose= -normFramePullMat P FFm := by
    unfold normFramePullMat
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,f,Matrix.neg_mul,Matrix.mul_neg,mul_assoc]
  intro i j
  exact congrArg (fun A : FrameMat=>A j i) H


theorem norm_cut_ricci_tracefree_and_maxwell_energy
    {G FF : Cov2} {x : F} (e : Ix4→F) (eq : EinsteinMaxwellAt G FF x)
    (ortho : ∀i j,chartB G x (e i) (e j)=normDFrame i j)
    (alt : ∀i j,FF x i j= -FF x j i) :
    let Ric := normFramePullMat (normFrameRows e) (Matrix.of (ricci G x))
    let AF := normFramePullMat (normFrameRows e) (FF x)
    (-(Ric 0 0)+(∑i:Ix3,Ric i.succ i.succ)=0)
      ∧ (2*Ric 0 0=(∑a,∑b,(AF a b)^2)) := by
  intro Ric AF
  let BF : Cov2 := fun _=>AF
  have readEin (i j : Ix4) : Ric i j=2*emStress normFlatFrame BF x i j :=
    norm_actual_Einstein_frame_stress e eq ortho i j
  have H (i j : Ix4) : BF x i j= -BF x j i :=
    norm_actual_Faraday_frame_alt (normFrameRows e) (FF x) alt i j
  constructor
  · have t := norm_flat_stress_trace_zero BF x
    rw [Fin.sum_univ_succ] at t
    simp only [normFrameSign,Fin.succ_ne_zero,ite_false,ite_true,one_mul,neg_one_mul] at t
    simp_rw [readEin]
    rw [←Finset.mul_sum]
    linarith only [t]
  · rw [readEin,norm_flat_stress_energy BF x H]
    unfold normFrameSquare
    change 2*(2*((∑a,∑b,(AF a b)^2)/4))=_
    ring

end
end EMClassification
#print axioms EMClassification.norm_actual_Einstein_frame_stress
#print axioms EMClassification.norm_actual_Faraday_frame_alt
#print axioms EMClassification.norm_cut_ricci_tracefree_and_maxwell_energy