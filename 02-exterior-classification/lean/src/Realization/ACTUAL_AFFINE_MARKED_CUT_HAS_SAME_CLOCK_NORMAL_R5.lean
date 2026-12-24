
import TOD2_REALIZATION_ACTUAL_MARKED_AFFINE_END_VELOCITY_IN_NATIVE_CHART_R3
import TOD2_REALIZATION_ACTUAL_NORMAL_FROM_SAME_INVERSE_CLOCK_ROW_R2

/-! Read the actual normal and all spatial fundamental forms in a
marked stationary Cartesian cut, with its own metric and time orientation. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology TopologicalSpace MPCenters
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2220000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem original_actual_marked_affine_cut_pays_same_normal_and_two_fundamental_forms
    (U:Opens E) (f:U→M) (Fs:ContMDiff STModel STModel ∞ f)
    (G:MetricField M) (GS:SmoothTwoTensor G) (Lg:LorentzSignature G)
    (V:(x:M)→TVec x)
    (A:Cov2) (J:U→E≃L[ℝ]E)
    (DJ:∀z,(J z).toContinuousLinearMap=mfderiv STModel STModel f z)
    (metric:∀z u v,G (f z) (J z u) (J z v)=chartB A z.val u v)
    (R τ:ℝ) (ι:SpaceModel→M) (y:∀ x:SpaceModel,R<‖x‖→U)
    (Y:∀x X,originalActualAffineCartesianTimeSlice τ x=(y x X).val)
    (I:∀x X,ι x=f (y x X))
    (room:∀x X,MetricConnectionAt A (y x X).val∧MetricJetAt A (y x X).val∧
      (A (y x X).val).det≠0∧((A (y x X).val)⁻¹) 0 0<0)
    (Obs:∀x X,0<axisRead 0 ((J (y x X)).symm (V (f (y x X))))) :
    let b:=originalActualAffineCartesianTimeSlice τ
    let N:=fun x=>originalActualInverseClockNormal (A (b x))
    ∃n:(x:SpaceModel)→TVec (ι x),IsFutureUnitNormal G V ι n {x|R<‖x‖}∧
      (∀x X,(n x:E)=J (y x X) (N x))∧
      ∀x:SpaceModel,R<‖x‖→∀i j,endH G ι x i j=inducedCoord A b x i j∧
        endK G ι n x i j=secondCoord A b (fun _=>N x) x i j := by
  classical
  intro b N
  let n:(x:SpaceModel)→TVec (ι x):=fun x=>if X:R<‖x‖ then (J (y x X) (N x):E) else 0
  have eq (x:SpaceModel) (X:R<‖x‖) : (n x:E)=J (y x X) (N x):=dite_eq_left X
  have Gm (x:SpaceModel) (X:R<‖x‖) (u v:E) :
      G (f (y x X)) (J (y x X) u) (J (y x X) v)=chartB (fun _=>A (b x)) 0 u v:=by
    rw [metric,chartB_eval,chartB_eval,show b x=(y x X).val from Y x X]
  have germ (x:SpaceModel) (X:R<‖x‖) :
      ∀ᶠ z in 𝓝 x,∃w:U,b z=w.val∧ι z=f w :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem X).mono (fun z Z=>⟨y z Z,Y z Z,I z Z⟩)
  have units (x:SpaceModel) (X:R<‖x‖) :=
    original_actual_inverse_clock_true_normal_and_lowered_row (A (b x))
      (isUnit_iff_ne_zero.mpr (by rw [show b x=(y x X).val from Y x X]; exact (room x X).2.2.1))
      (by rw [show b x=(y x X).val from Y x X]; exact (room x X).2.2.2)
  refine ⟨n,?_,eq,?_⟩
  · intro x X
    change R<‖x‖ at X
    have un:=units x X
    have normal : G (ι x) (n x) (n x)= -1:=by rw [I x X,eq x X,Gm x X]; exact un.2.2.2.1
    have fut : G (ι x) (n x) (V (ι x))<0:=by
      rw [I x X,eq x X]
      conv_lhs => rw [←(J (y x X)).apply_symm_apply (V (f (y x X)))]
      rw [Gm x X,un.2.2.1]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr un.1) (Obs x X)
    refine ⟨normal,⟨normal.trans_lt (by norm_num),fut⟩,?_⟩
    intro u
    have d := original_actual_affine_cartesian_cut_velocity_in_same_native_chart U f Fs J DJ
      ι τ x (y x X) (Y x X) (germ x X) u
    change G (ι x) (n x) (mfderiv CutModel STModel ι x u:E)=0
    let g:E→L[ℝ]E→L[ℝ]ℝ:=G (f (y x X))
    have E₀ : G (ι x) (n x) (mfderiv CutModel STModel ι x u:E)=
        g (J (y x X) (N x)) (J (y x X) (mpActualEuclideanAssembleSpatialCL u)):=by
      rw [I x X]
      exact congrArg₂ (fun a b:E=>g a b) (eq x X) d
    have E₁ := Gm x X (N x) (mpActualEuclideanAssembleSpatialCL u)
    have E₂ := un.2.2.1 (mpActualEuclideanAssembleSpatialCL u)
    have Z : axisRead 0 (mpActualEuclideanAssembleSpatialCL u)=0:=by
      change axisRead 0 (∑i:Ix3,u i • eAxis i.succ)=0
      simp [map_sum,map_smul,axisRead,eAxis,Ne.symm (Fin.succ_ne_zero _)]
    exact E₀.trans (E₁.trans (E₂.trans (by rw [Z,mul_zero])))
  · intro x X i j
    have S : ContDiffAt ℝ ∞ b x:=(contDiff_const.add mpActualEuclideanAssembleSpatialCL.contDiff).contDiffAt
    have L:=room x X
    exact original_actual_end_h_and_K_read_from_same_natively_embedded_fields
      U f Fs G GS Lg A J DJ metric ι n b x (y x X) (Y x X) S (germ x X)
      L.1 L.2.1 L.2.2.1 (N x) (eq x X) i j

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_marked_affine_cut_pays_same_normal_and_two_fundamental_forms
