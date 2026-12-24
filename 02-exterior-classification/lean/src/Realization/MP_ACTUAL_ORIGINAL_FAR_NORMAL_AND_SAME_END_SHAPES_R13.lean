import TOD2_REALIZATION_ACTUAL_OPEN_CUT_ENDH_ENDK_IN_SAME_NATIVE_COORDINATES_R10
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_FLAT_TIME_CUT_H_AND_ZERO_K_R7
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_METRIC_CONNECTION_JET_ON_PUNCTURED_ROOM_R2
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_H_SQUARED_AF_FALLOFF_R6

/-! The very same original MP end has the physical future unit
normal, conformal Cartesian h and vanishing K. No asserted native
chart is substituted for the ambient chart chosen in endH/endK. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
variable {k:ℕ} {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem mp_actual_marked_flat_cut_supplies_native_normal_metric_and_second_form
    (P:MPCenters k) (f:P.actualMPExteriorOpen→M) (Fs:ContMDiff STModel STModel ∞ f)
    (G:MetricField M) (V:(x:M)→TVec x) (GS:SmoothTwoTensor G) (gLor:LorentzSignature G)
    (J:P.actualMPExteriorOpen→E≃L[ℝ]E) (DJ:∀y,(J y).toContinuousLinearMap=mfderiv STModel STModel f y)
    (H:∀y a b,G (f y) (J y a) (J y b)=P.actualMPManifoldExteriorMetric y a b)
    (O:∀y u,FutureCausal G V (f y) (J y u)↔
      FutureCausal P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver y u)
    (R:ℝ) (ι:SpaceModel→M)
    (_Is:ContMDiffOn CutModel STModel ∞ ι {x:SpaceModel|R<‖x‖})
    (xy:∀x:SpaceModel,R<‖x‖→∀i,WithLp.ofLp x≠P.center i)
    (I:∀x:SpaceModel,∀X:R<‖x‖,ι x=f (P.mpActualOriginalNativeCartesianStationaryProduct
      (0,⟨WithLp.ofLp x,xy x X⟩))) :
    ∃n:(x:SpaceModel)→TVec (ι x),IsFutureUnitNormal G V ι n {x|R<‖x‖}∧
      ∀x:SpaceModel,R<‖x‖→∀i j,
        endH G ι x i j=(if i=j then (P.actualMPAmbientH (WithLp.ofLp x))^2 else 0)∧
        endK G ι n x i j=0 := by
  let b:SpaceModel→E:=mpActualEuclideanAssembleSpatialCL
  let y (x:SpaceModel) (X:R<‖x‖):P.actualMPExteriorOpen:=
    P.mpActualOriginalNativeCartesianStationaryProduct (0,⟨WithLp.ofLp x,xy x X⟩)
  let h:=fun x:SpaceModel=>P.actualMPAmbientH (WithLp.ofLp x)
  let N:=fun x:SpaceModel=>h x • eAxis 0
  let n:(x:SpaceModel)→TVec (ι x):=fun x=>if X:R<‖x‖ then (J (y x X) (N x):E) else 0
  have eq (x:SpaceModel) (X:R<‖x‖) : (n x:E)=J (y x X) (N x):=dite_eq_left X
  have Y (x:SpaceModel) (X:R<‖x‖) : b x=(y x X).val:=
    mp_actual_Euclidean_assemble_same_spatial_rows x
  have flat (x:SpaceModel) (X:R<‖x‖) (w:E) :=
    P.actual_mp_manifold_ext_same_observer_signature_and_contraction.2 (y x X) w
  have nNative (x:SpaceModel) (X:R<‖x‖) :
      P.actualMPManifoldExteriorMetric (y x X) (N x) (N x)= -1∧
      P.actualMPManifoldExteriorMetric (y x X) (N x) (P.actualMPManifoldExteriorObserver (y x X))<0 := by
    have hpos : 0<h x:=P.actualMPAmbientH_pos _
    have E₀ : P.actualMPManifoldExteriorMetric (y x X) (N x)
        (P.actualMPManifoldExteriorObserver (y x X))= -((h x)^2)⁻¹*h x := by
      have B:axisRead 0 (N x)=h x:=by simp [N,axisRead,eAxis]
      have R₀ : P.H ⟨normMPNativeSpatialProjection (y x X).val,
          P.actual_mp_exterior_in_original_spatial_model (y x X)⟩=h x:=by
        change P.actualMPAmbientH (normMPNativeSpatialProjection
          (actualMPAssembleCartesian (0,WithLp.ofLp x)))=P.actualMPAmbientH (WithLp.ofLp x)
        rw [(actual_mp_assemble_cartesian_reads_both_true_coordinates (0,WithLp.ofLp x)).2]
      rw [flat x X (N x),B,R₀]
    refine ⟨?_,E₀.symm ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr (pow_pos hpos 2))) hpos⟩
    have Y₀ : N x=h x • P.actualMPManifoldExteriorObserver (y x X):=rfl
    calc
      _=P.actualMPManifoldExteriorMetric (y x X) (N x) (h x • P.actualMPManifoldExteriorObserver (y x X)):=
        congrArg (P.actualMPManifoldExteriorMetric (y x X) (N x)) Y₀
      _= -1:=by
        rw [map_smul,E₀,smul_eq_mul]
        field_simp [hpos.ne']
  have room (x:SpaceModel) (X:R<‖x‖) : ∀ᶠ z in 𝓝 x,
      ∃w:P.actualMPExteriorOpen,b z=w.val∧ι z=f w :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem X).mono (fun z Z=>⟨y z Z,Y z Z,I z Z⟩)
  refine ⟨n,?_,?_⟩
  · intro x X
    have X₀:R<‖x‖:=X
    have I₀:ι x=f (y x X₀):=I x X₀
    have nc:=nNative x X₀
    have M₀:G (ι x) (n x) (n x)= -1:=by
      rw [I₀,eq x X₀,H,nc.1]
    have FC:FutureCausal G V (ι x) (n x):=by
      rw [I₀,eq x X₀]
      exact (O _ _).mpr ⟨nc.1.le.trans (by norm_num),nc.2⟩
    refine ⟨M₀,⟨M₀.trans_lt (by norm_num),FC.2⟩,?_⟩
    intro u
    let a:=extChartAt STModel (y x X₀)
    let w:SpaceModel→P.actualMPExteriorOpen:=a.symm∘b
    have A : b x∈a.target:=by
      rw [Y x X₀,←actual_euclidean_open_subtype_forward_reads_the_original_value P.actualMPExteriorOpen (y x X₀) (y x X₀)]
      exact a.map_source (mem_extChartAt_source (y x X₀))
    have Br : ∀ᶠ z in 𝓝 x,b z∈a.target:=mpActualEuclideanAssembleSpatialCL.continuous.continuousAt.eventually
      ((isOpen_extChartAt_target (y x X₀)).mem_nhds A)
    have we : ι=ᶠ[𝓝 x](f∘w):=by
      filter_upwards [room x X₀,Br] with z Z Zt
      obtain ⟨q,Za,Q⟩:=Z
      have q0 : w z=q:=Subtype.ext
        ((actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
          P.actualMPExteriorOpen (y x X₀) (b z) Zt 0).1.trans Za)
      change ι z=f (w z)
      rw [Q,q0]
    have wx:w x=y x X₀:=Subtype.ext
      ((actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
        P.actualMPExteriorOpen (y x X₀) (b x) A 0).1.trans (Y x X₀))
    have dA:MDifferentiableAt STModel STModel a.symm (b x):=
      (contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) (y x X₀) |>.contMDiffAt
        ((isOpen_extChartAt_target (y x X₀)).mem_nhds A)).mdifferentiableAt (by simp)
    have dB:MDifferentiableAt CutModel STModel b x:=
      mdifferentiableAt_iff_differentiableAt.mpr mpActualEuclideanAssembleSpatialCL.differentiableAt
    have dW:MDifferentiableAt CutModel STModel w x:=dA.comp x dB
    have du:(mfderiv CutModel STModel w x u:E)=mpActualEuclideanAssembleSpatialCL u:=by
      have T : (mfderiv CutModel STModel b x u:E)=mpActualEuclideanAssembleSpatialCL u:=by
        rw [mfderiv_eq_fderiv,mpActualEuclideanAssembleSpatialCL.fderiv]
        rfl
      have D₁ : (mfderiv CutModel STModel w x u:E)=
          (mfderiv STModel STModel a.symm (b x) (mfderiv CutModel STModel b x u):E):=
        mfderiv_comp_apply x dA dB u
      have D₂ : (mfderiv STModel STModel a.symm (b x) (mfderiv CutModel STModel b x u):E)=
          (mfderiv STModel STModel a.symm (b x) (mpActualEuclideanAssembleSpatialCL u):E):=
        congrArg (fun a₀:E=>(mfderiv STModel STModel a.symm (b x) a₀:E)) T
      exact D₁.trans (D₂.trans ((actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
        P.actualMPExteriorOpen (y x X₀) (b x) A (mpActualEuclideanAssembleSpatialCL u)).2))
    have dF:MDifferentiableAt STModel STModel f (y x X₀):=
      Fs.contMDiffAt.mdifferentiableAt (by simp)
    have TT : (mfderiv CutModel STModel ι x u:E)=J (y x X₀) (mpActualEuclideanAssembleSpatialCL u):=by
      have D₁ : (mfderiv CutModel STModel ι x u:E)=(mfderiv CutModel STModel (f∘w) x u:E):=
        congrArg (fun K:SpaceModel→L[ℝ]E=>K u) (we.mfderiv_eq (I:=CutModel) (I':=STModel))
      have D₂ : (mfderiv CutModel STModel (f∘w) x u:E)=
          (mfderiv STModel STModel f (y x X₀) (mfderiv CutModel STModel w x u):E):=
        mfderiv_comp_apply_of_eq x dF dW wx u
      have D₃ : (mfderiv STModel STModel f (y x X₀) (mfderiv CutModel STModel w x u):E)=
          J (y x X₀) (mfderiv CutModel STModel w x u):=
        congrArg (fun K:E→L[ℝ]E=>K (mfderiv CutModel STModel w x u)) (DJ (y x X₀)).symm
      exact D₁.trans (D₂.trans (D₃.trans (congrArg (fun a:E=>J (y x X₀) a) du)))
    change G (ι x) (n x) ((mfderiv CutModel STModel ι x u:E))=0
    calc
      _=G (f (y x X₀)) (J (y x X₀) (N x)) (J (y x X₀) (mpActualEuclideanAssembleSpatialCL u)):=by
        rw [I₀]
        exact congrArg₂ (fun a b:E=>G (f (y x X₀)) a b) (eq x X₀) TT
      _=P.actualMPManifoldExteriorMetric (y x X₀) (N x) (mpActualEuclideanAssembleSpatialCL u):=H _ _ _
      _=0:=by
        obtain ⟨L,Lr⟩:=P.actual_mp_manifold_ext_same_observer_signature_and_contraction.1 (y x X₀)
        have sym (a b:TVec (y x X₀)) : P.actualMPManifoldExteriorMetric (y x X₀) a b=
            P.actualMPManifoldExteriorMetric (y x X₀) b a:=by
          refine (Lr a b).trans (Eq.trans ?_ (Lr b a).symm)
          apply congrArg₂ (·+·)
          · exact congrArg Neg.neg (mul_comm _ _)
          · exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
        refine (sym _ _).trans ?_
        change P.actualMPManifoldExteriorMetric (y x X₀) (mpActualEuclideanAssembleSpatialCL u)
          (h x • P.actualMPManifoldExteriorObserver (y x X₀))=0
        rw [map_smul,flat x X₀]
        have Z : axisRead 0 (mpActualEuclideanAssembleSpatialCL u)=0:=by
          change axisRead 0 (∑i:Ix3,u i • eAxis i.succ)=0
          simp [map_sum,map_smul,axisRead,eAxis,Ne.symm (Fin.succ_ne_zero _)]
        rw [Z,mul_zero,smul_zero]
  · intro x X i j
    have ℓ := P.mp_actual_native_punctured_metric_regular_connection_and_jet (y x X)
    have D := original_actual_end_h_and_K_read_from_same_natively_embedded_fields P.actualMPExteriorOpen f Fs G GS gLor
      P.actualMPFullNativeMetric J DJ H ι n b x (y x X) (Y x X) mpActualEuclideanAssembleSpatialCL.contDiff.contDiffAt
      (room x X) ℓ.1 ℓ.2.1 ℓ.2.2 (N x) (eq x X) i j
    have K := mp_actual_native_flat_time_cut_spatial_metric_and_second_form P x (xy x X) i j
    exact ⟨D.1.trans K.1,D.2.trans K.2⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_marked_flat_cut_supplies_native_normal_metric_and_second_form
