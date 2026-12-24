import TOD4_S1_ACTUAL_LOCAL_PRIMITIVE_AE_ORIGINAL_AFFINE_SPEED_R3
import TOD6_HORIZON_ACTUAL_ORIGINAL_PHASE_FROM_AFFINE_AUX_AT_POINT
import TOD6_HORIZON_ACTUAL_AUX_METRIC_REGULAR_AT_EDGE
import TOD6_HORIZON_ACTUAL_AFFINE_AUX_CLOCK_PRODUCT_LIPSCHITZ
import TOD6_HORIZON_ACTUAL_AFFINE_VELOCITY_UNIT_PHYSICAL_PHASE

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold Interval ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A local actual affine null arc, originally parametrized by a rough
increasing time, is a genuine normalized original phase after the
single global auxiliary-length clock of the same curve. In particular
the new phase agrees with the original curve, rather than an arbitrary
integral curve through one point. -/
theorem ClassificationInput.actualS1_same_global_auxiliary_clock_has_original_normalized_physical_phase_germ
    (H : ClassificationInput (M:=M) (S:=S)) (O : (p : M)→TVec p)
    (p : M) (b x v : ℝ→SpaceTimeModel) (γ : ℝ→M)
    (τ ρ F ψ : ℝ→ℝ) (a d t α β m : ℝ) (T : t∈Ioo a d)
    (ab : α≤β) (m0 : 0<m) (C : NNReal)
    (Lip : LipschitzOnWith C τ (Ioo a d)) (into : MapsTo τ (Ioo a d) (Icc α β))
    (read : EqOn b (x∘τ) (Ioo a d))
    (native : ∀ᶠ s in 𝓝 t,γ s=(extChartAt STModel p).symm (b s))
    (K : Set M) (baseK : ∀ᶠ s in 𝓝 t,γ s∈K)
    (target : ∀ s∈Icc α β,x s∈(extChartAt STModel p).target)
    (smoothObserver : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime O j) y)
    (timelikeK : ∀ y∈K,H.g y (O y) (O y)<0)
    (vel : ∀ s∈Icc α β,HasDerivAt x (v s) s)
    (acc : ∀ r∈Icc α β,HasDerivAt v (-chartGamma (coordTensor H.g p) (x r) (v r) (v r)) r)
    (null : ∀ r∈Icc α β,chartB (coordTensor H.g p) (x r) (v r) (v r)=0)
    (future : ∀ r∈Icc α β,chartB (coordTensor H.g p) (x r) (v r)
      (writtenTime H.timeDirection p (x r))≤0)
    (Dcont : ContinuousOn (fun s=>Real.sqrt
      (H.originalAuxiliaryNullMetric O p (x s) (v s) (v s))) (Icc α β))
    (Dlow : ∀ s∈Icc α β,m≤Real.sqrt (H.originalAuxiliaryNullMetric O p (x s) (v s) (v s)))
    (pace : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→∃ u≥0,HasDerivAt τ u s)
    (realρ : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      ρ s=Real.sqrt (H.originalAuxiliaryNullMetric O p (b s) (deriv b s) (deriv b s)))
    (Fdiff : ∀ a b,a≤b→F b-F a=∫ v in a..b,ρ v)
    (ψC : Continuous ψ) (left : ∀ s,ψ (F s)=s) (right : ∀ s,F (ψ s)=s) :
    ∃ c : ℝ→M×SpaceTimeModel,
      (∀ᶠ s in 𝓝 (F t),H.OriginalNormalizedNullAt O c s ∧
        (⟨c s⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K) ∧
      (Prod.fst∘c)=ᶠ[𝓝 (F t)](γ∘ψ) := by
  let D := fun s=>Real.sqrt (H.originalAuxiliaryNullMetric O p (x s) (v s) (v s))
  obtain ⟨Len,E,_,LenD,Elow,EqE⟩ := horizon_actual_affine_aux_density_clip_clock D α β m ab Dcont Dlow
  obtain ⟨Kcap,KB⟩ := (show IsCompact (Icc α β) from isCompact_Icc).exists_bound_of_continuousOn Dcont
  let M₂ : NNReal := ⟨max Kcap 0,le_max_right _ _⟩
  have LC := horizon_actual_affine_aux_clock_product_lipschitz Len E τ (Icc α β) (Ioo a d)
    (convex_Icc α β) M₂ C Lip into (fun s _=>LenD s)
    (fun s Z=>by rw [EqE Z,←Real.norm_eq_abs]; exact (KB s Z).trans (le_max_left _ _))
  have hJ := Tod4.actualS1_same_true_affine_arc_local_primitive_reads_native_speed
    (H.originalAuxiliaryNullMetric O p) x v b τ Len E ρ (Ioo a d) isOpen_Ioo (Icc α β)
    read into vel LenD (fun s Z=>EqE Z) pace realρ
  obtain ⟨q,_qC,qD,_qAt,R⟩ := Tod4.actualS1_same_rough_curve_after_global_length_reads_local_affine_inverse
    ρ F ψ Len τ x b a d t T (M₂*C) ψC right left Fdiff LC hJ
    ((show ∀ᶠ s in 𝓝 t,s∈Ioo a d from isOpen_Ioo.mem_nhds T).mono (fun s S=>read S)) E m m0 LenD Elow
  let η := fun s=>q (Len (τ t)+(s-F t))
  let c := fun s=>phaseOut p (x (η s),(D (η s))⁻¹ • v (η s))
  have Snear : ∀ᶠ s in 𝓝 t,s∈Ioo a d ∧
        γ s=(extChartAt STModel p).symm (b s) ∧ γ s∈K :=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo a d from isOpen_Ioo.mem_nhds T).and (native.and baseK)
  have near : ∀ᶠ s in 𝓝 (F t),ψ s∈Ioo a d ∧
      γ (ψ s)=(extChartAt STModel p).symm (b (ψ s)) ∧ γ (ψ s)∈K := by
    have h := (ψC.continuousAt (x:=F t)).tendsto
    rw [left] at h
    exact h.eventually Snear
  have data : ∀ᶠ s in 𝓝 (F t),η s∈Icc α β ∧ (c s).1=γ (ψ s) ∧ (c s).1∈K := by
    filter_upwards [R,near] with s Q S
    have I : η s∈Icc α β := by
      change q (Len (τ t)+(s-F t))∈Icc α β
      rw [←Q.1]
      exact into S.1
    have P : (c s).1=γ (ψ s) := by
      change (extChartAt STModel p).symm (x (η s))=γ (ψ s)
      rw [S.2.1,Q.2]
    exact ⟨I,P,P.symm ▸ S.2.2⟩
  refine ⟨c,?_,data.mono (fun _ S=>S.2.1)⟩
  filter_upwards [data] with s S
  have ηJ : HasDerivAt η ((D (η s))⁻¹) s := by
    have aff : HasDerivAt (fun z=>Len (τ t)+(z-F t)) 1 s := by
      simpa only [id_eq] using ((hasDerivAt_id s).sub_const (F t)).const_add (Len (τ t))
    have P := (qD (Len (τ t)+(s-F t))).scomp s aff
    change HasDerivAt η (1 • (E (η s))⁻¹) s at P
    simpa only [one_smul,EqE S.1] using P
  have Dp : 0<H.originalAuxiliaryNullMetric O p (x (η s)) (v (η s)) (v (η s)) :=
    Real.sqrt_pos.mp (m0.trans_le (Dlow _ S.1))
  have Y : (extChartAt STModel p).symm (x (η s))∈K := S.2.2
  have diffAux (j : M) (J : (extChartAt STModel p).symm (x (η s))∈(extChartAt STModel j).source) :
      DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O j)
        (extChartAt STModel j ((extChartAt STModel p).symm (x (η s)))) :=
    (H.original_auxiliary_metric_smooth_at_actual_observer_point O smoothObserver
      (timelikeK _ Y) j J).differentiableAt (by simp)
  obtain ⟨J,_⟩ := H.actual_original_phase_from_affine_aux_inverse_at_point O p x v η s
    (target _ S.1) diffAux (H.original_auxiliary_metric_always_symmetric O) Dp ηJ (vel _ S.1) (acc _ S.1)
  exact ⟨J,H.actual_affine_null_velocity_enters_original_unit_phase O K p (x (η s)) (v (η s))
    (target _ S.1) S.2.2 Dp (null _ S.1) (future _ S.1)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_global_auxiliary_clock_has_original_normalized_physical_phase_germ
