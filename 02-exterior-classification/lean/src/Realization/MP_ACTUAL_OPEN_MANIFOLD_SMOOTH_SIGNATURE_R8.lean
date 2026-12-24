import TOD2_REALIZATION_MP_ACTUAL_OPEN_MANIFOLD_FIELDS_R6

/-! Smoothness and the positive spatial/time splitting on the
actual punctured manifold, still using precisely its Cartesian
native tensors. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace Matrix ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem actual_mp_manifold_exterior_native_coefficients_smooth (P:MPCenters k)
    (x:P.actualMPExteriorOpen) :
    (∀i j,ContDiffAt ℝ ∞ (fun z=>P.actualMPFullNativeMetric z i j) x.val)∧
    ∀i j,ContDiffAt ℝ ∞ (fun z=>P.actualMPFullNativeFaraday z i j) x.val := by
  let y:P.Exterior:=⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
  have H : ContDiffAt ℝ ∞ P.actualMPFullNativeH x.val :=
    (P.actualMP_native_exterior_smooth_field_and_axis_gradient y).1.comp x.val
      normMPNativeSpatialProjection.contDiff.contDiffAt
  have H0 : P.actualMPFullNativeH x.val≠0 := (P.actualMPAmbientH_pos y.val).ne'
  have d (i:Ix3) : ContDiffAt ℝ ∞ (fun z=>P.actualMPFullNativeLogGradient z i) x.val :=
    ((P.actualMP_native_exterior_log_first_grad_smooth y).2 i).comp x.val
      normMPNativeSpatialProjection.contDiff.contDiffAt
  constructor
  · intro i j
    by_cases ij:i=j
    · subst j
      unfold actualMPFullNativeMetric mpStaticNativeMetric
      simp only [Matrix.diagonal_apply_eq]
      refine Fin.cases ?_ (fun a=>?_) i
      · exact ((H.pow 2).inv (pow_ne_zero 2 H0)).neg
      · exact H.pow 2
    · simp only [actualMPFullNativeMetric,mpStaticNativeMetric,Matrix.diagonal_apply_ne _ ij]
      exact contDiffAt_const
  · intro i j
    refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
    · exact contDiffAt_const
    · exact (H.inv H0).mul (d b)
    · exact (H.inv H0).neg.mul (d a)
    · exact contDiffAt_const

theorem actual_mp_manifold_ext_same_native_tensor_smooth (P:MPCenters k)
    (G:Cov2) (C:∀x:P.actualMPExteriorOpen,∀ i j,ContDiffAt ℝ ∞ (fun z=>G z i j) x.val) :
    SmoothTwoTensor (fun x:P.actualMPExteriorOpen=>chartB G x.val) := by
  intro p e u v
  let m:=fun (i j:Ix4) (z:E)=>G z i j*(u i*v j)
  have CD (i j:Ix4) : ContDiffOn ℝ ∞ (m i j) e.target := by
    intro z Z
    have Q : (e.symm z).val=z :=
      (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
        P.actualMPExteriorOpen p z Z (0:E)).1
    have Cij : ContDiffAt ℝ ∞ (fun w:E=>G w i j) z :=
      Q ▸ C (e.symm z) i j
    exact (Cij.mul contDiffAt_const).contDiffWithinAt
  have DS (i:Ix4) : ContDiffOn ℝ ∞ (fun z:E=>∑ j:Ix4,m i j z) e.target :=
    ContDiffOn.sum (s:=Finset.univ) (fun j _=>CD i j)
  have S : ContDiffOn ℝ ∞ (fun z:E=>∑ i:Ix4,∑ j:Ix4,m i j z) e.target :=
    ContDiffOn.sum (s:=Finset.univ) (fun i _=>DS i)
  refine S.congr ?_
  intro z Z
  obtain ⟨pZ,Ju⟩:=actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
    P.actualMPExteriorOpen p z Z u
  have Jv:=(actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
    P.actualMPExteriorOpen p z Z v).2
  change chartB G (e.symm z).val
    (show E from mfderiv STModel STModel e.symm z u)
    (show E from mfderiv STModel STModel e.symm z v)=∑ i:Ix4,∑j:Ix4,m i j z
  have A : (show E from mfderiv STModel STModel e.symm z u)=u:=Ju
  have B : (show E from mfderiv STModel STModel e.symm z v)=v:=Jv
  have AB : ((show E from mfderiv STModel STModel e.symm z u),
      (show E from mfderiv STModel STModel e.symm z v))=(u,v) := Prod.ext A B
  have C : ((e.symm z).val,(show E from mfderiv STModel STModel e.symm z u),
      (show E from mfderiv STModel STModel e.symm z v))=(z,u,v) := Prod.ext pZ AB
  exact (congrArg (fun a:E×E×E=>chartB G a.1 a.2.1 a.2.2) C).trans (chartB_eval G z u v)

theorem actual_mp_manifold_ext_smooth_true_fields (P:MPCenters k) :
    SmoothTwoTensor P.actualMPManifoldExteriorMetric∧SmoothTwoTensor P.actualMPManifoldExteriorFaraday :=
  ⟨P.actual_mp_manifold_ext_same_native_tensor_smooth _ (fun x=>(P.actual_mp_manifold_exterior_native_coefficients_smooth x).1),
   P.actual_mp_manifold_ext_same_native_tensor_smooth _ (fun x=>(P.actual_mp_manifold_exterior_native_coefficients_smooth x).2)⟩

theorem actual_mp_manifold_ext_same_observer_signature_and_contraction (P:MPCenters k) :
    LorentzSignature P.actualMPManifoldExteriorMetric ∧
    ∀x:P.actualMPExteriorOpen,
      let y:P.Exterior:=⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
      ∀u:TVec x,P.actualMPManifoldExteriorMetric x u (P.actualMPManifoldExteriorObserver x)=
        -((P.H y)^2)⁻¹*axisRead 0 u := by
  have h (x:P.actualMPExteriorOpen) :
      let y:P.Exterior:=⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
      (∃ A:TVec x≃L[ℝ]E,∀ u v,
        P.actualMPManifoldExteriorMetric x u v= -(A u 0*A v 0)+∑ i:Ix3,A u i.succ*A v i.succ) ∧
        ∀u:TVec x,P.actualMPManifoldExteriorMetric x u (P.actualMPManifoldExteriorObserver x)=
          -((P.H y)^2)⁻¹*axisRead 0 u := by
    intro y
    let g:E→L[ℝ]E→L[ℝ]ℝ:=P.actualMPManifoldExteriorMetric x
    let T:E:=P.actualMPManifoldExteriorObserver x
    let ℓ:=axisRead 0
    let C:=((P.H y)^2)⁻¹
    have H0 : 0<P.H y := lt_of_lt_of_le zero_lt_one (norm_mp_actual_harmonic_margin P y).1
    have C0:0<C := inv_pos.mpr (pow_pos H0 2)
    have s (u v:E) : g u v=-C*(u 0*v 0)+(P.H y)^2*
        spatialDot (normMPNativeSpatialProjection u) (normMPNativeSpatialProjection v) := by
      exact (P.actual_mp_manifold_ext_metric_bilinear x u v).trans (by
        change -(P.H y)^(-2:ℤ)*u 0*v 0+(P.H y)^2*
          spatialDot (normMPNativeSpatialProjection u) (normMPNativeSpatialProjection v)=_
        rw [show (P.H y)^(-2:ℤ)=((P.H y)^2)⁻¹ by simp]
        dsimp only [C]
        ring)
    have symm (u v:E) : g u v=g v u := by
      rw [s,s]
      unfold spatialDot
      simp only [mul_comm (u 0) (v 0),fun i=>mul_comm (normMPNativeSpatialProjection u i) (normMPNativeSpatialProjection v i)]
    have time : ℓ T=1:=by simp [ℓ,T,actualMPManifoldExteriorObserver,axisRead,eAxis]
    have vel : normMPNativeSpatialProjection T=0 := (norm_MP_native_spatial_projection_axes 0).1
    have b (u:E) : g u T= -C*ℓ u := by
      rw [s,vel]
      simp [spatialDot,show T 0=1 from time,show ℓ u=u 0 from rfl]
    have pos (u:E) (U:ℓ u=0) (NZ:u≠0) : 0<g u u := by
      have Uz:u 0=0:=U
      have V : normMPNativeSpatialProjection u≠0 := by
        intro hV
        apply NZ
        ext i
        refine Fin.cases Uz (fun j=>?_) i
        exact congrFun hV j
      have D : 0<spatialDot (normMPNativeSpatialProjection u) (normMPNativeSpatialProjection u) := by
        let w:=normMPNativeSpatialProjection u
        have h₀:∃i,w i≠0 := by
          by_contra! B
          exact V (funext B)
        obtain ⟨i,Ni⟩:=h₀
        unfold spatialDot
        exact Finset.sum_pos' (fun j _=>mul_self_nonneg (w j))
          ⟨i,Finset.mem_univ _,mul_self_pos.mpr Ni⟩
      rw [s,Uz]
      simpa only [zero_mul,mul_zero,zero_add] using mul_pos (pow_pos H0 2) D
    exact ⟨actual_clock_dual_negative_line_and_positive_kernel_produce_Lorentz_CLE g ℓ T C C0 time symm b pos,b⟩
  exact ⟨fun x=>(h x).1,fun x=>(h x).2⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.actual_mp_manifold_exterior_native_coefficients_smooth
#print axioms EMClassification.MPCenters.actual_mp_manifold_ext_same_native_tensor_smooth
#print axioms EMClassification.MPCenters.actual_mp_manifold_ext_smooth_true_fields
#print axioms EMClassification.MPCenters.actual_mp_manifold_ext_same_observer_signature_and_contraction
