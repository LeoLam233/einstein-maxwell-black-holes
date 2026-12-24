import TOD2_REALIZATION_MP_ACTUAL_NATIVE_FLAT_TIME_CUT_H_AND_ZERO_K_R7

/-! For the actual affine Cartesian time slice, its physical second
form uses the time row of the same raised Christoffel tensor. There
is no independent K field and the sign is the public convention. -/
namespace EMClassification.ConverseGlue
open Set Function MPCenters
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1470000
local notation "E" => SpaceTimeModel

def originalActualAffineCartesianTimeSlice (τ:ℝ) (x:SpaceModel) : E :=
  τ • eAxis 0+mpActualEuclideanAssembleSpatialCL x

theorem original_actual_affine_Cartesian_cut_true_hessian_and_metric_rows
    (G:Cov2) (τ:ℝ) (x:SpaceModel) (i j:Ix3) :
    let b:=originalActualAffineCartesianTimeSlice τ
    let y:=b x
    (∀a:Ix4,embeddingAcceleration G b x i j a=christoffel G y a i.succ j.succ)∧
      inducedCoord G b x i j=G y i.succ j.succ := by
  intro b y
  have A (z:SpaceModel) (i:Ix3):embeddingVelocity b z i=eAxis i.succ:=by
    have H:fderiv ℝ b z=mpActualEuclideanAssembleSpatialCL:=
      (mpActualEuclideanAssembleSpatialCL.hasFDerivAt.const_add (τ • eAxis 0)).fderiv
    unfold embeddingVelocity
    rw [H]
    simpa only [embeddingVelocity,mpActualEuclideanAssembleSpatialCL.fderiv] using
      mp_actual_native_flat_time_cut_embedding_velocity z i
  have d (a:Ix4) : fderiv ℝ (fun z=>embeddingVelocity b z j a) x
      (WithLp.toLp 2 (fun k=>if i=k then (1:ℝ) else 0))=0 := by
    have E₀ : (fun z=>embeddingVelocity b z j a)=(fun _:SpaceModel=>(eAxis j.succ) a):=
      funext (fun z=>congrArg (fun w:E=>w a) (A z j))
    rw [E₀,(hasFDerivAt_const (𝕜:=ℝ) ((eAxis j.succ) a) x).fderiv,zero_apply]
  constructor
  · intro a
    unfold embeddingAcceleration
    rw [d a,A x i,A x j]
    simp [eAxis,y]
  · unfold inducedCoord
    rw [A x i,A x j]
    simp [eAxis,y]

theorem original_actual_affine_Cartesian_cut_K_reads_same_native_stationary_rows
    (G:Cov2) (τ:ℝ) (x:SpaceModel) (N:E) (lapse:ℝ) (i j:Ix3)
    (lower:∀b:Ix4,∑a:Ix4,G (originalActualAffineCartesianTimeSlice τ x) a b*N a=
      if b=0 then -lapse else 0)
    (stationary:chartPartial (fun y=>G y i.succ j.succ)
      (originalActualAffineCartesianTimeSlice τ x) 0=0) :
    let b:=originalActualAffineCartesianTimeSlice τ
    let y:=b x
    secondCoord G b (fun _=>N) x i j=
      lapse*((((G y)⁻¹) 0 0)*(chartPartial (fun z=>G z 0 j.succ) y i.succ+
        chartPartial (fun z=>G z 0 i.succ) y j.succ)+
      ∑k:Ix3,(((G y)⁻¹) 0 k.succ)*
        (chartPartial (fun z=>G z k.succ j.succ) y i.succ+
          chartPartial (fun z=>G z k.succ i.succ) y j.succ-
          chartPartial (fun z=>G z i.succ j.succ) y k.succ))/2 := by
  intro b y
  have A:=original_actual_affine_Cartesian_cut_true_hessian_and_metric_rows G τ x i j
  have C : secondCoord G b (fun _=>N) x i j=lapse*christoffel G y 0 i.succ j.succ := by
    unfold secondCoord
    change -(∑a:Ix4,∑c:Ix4,G y a c*N a*embeddingAcceleration G b x i j c)=_
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul]
    simp [y,b,lower]
    exact Or.inl (A.1 0)
  rw [C]
  unfold christoffel
  rw [Fin.sum_univ_succ]
  change lapse*(((((G y)⁻¹) 0 0)*(chartPartial (fun z=>G z 0 j.succ) y i.succ+
    chartPartial (fun z=>G z 0 i.succ) y j.succ-chartPartial (fun z=>G z i.succ j.succ) y 0)+_)/2)=_
  rw [stationary,sub_zero]
  ring

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_affine_Cartesian_cut_true_hessian_and_metric_rows
#print axioms EMClassification.ConverseGlue.original_actual_affine_Cartesian_cut_K_reads_same_native_stationary_rows
