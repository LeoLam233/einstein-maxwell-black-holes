import C30RSeat03JointFamily
import C30RSeat03CornerCutEstimate
open Set Filter Function Metric Matrix
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification.Tod4
noncomputable section

private theorem c30r_common_signed_error_while_the_true_metric_and_foot_both_vary
    (M : C30RJointParameter→ℝ) (R:Set C30RJointParameter) (Ro : IsOpen R) (MS : ContDiffOn ℝ ∞ M R)
    (Z : Set (C30RJointCenter×ℝ×SpaceTimeModel)) (compact : IsCompact Z) (inc : ∀ q∈Z,((0:ℝ),q)∈R) :
    ∃ η>0,∃ K≥0,∀ q∈Z,∀ e:ℝ,|e|≤η → (e,q)∈R ∧ |M (e,q)-M (0,q)|≤K*|e| := by
  let f : C30RJointCenter×ℝ×SpaceTimeModel→C30RJointParameter := fun q=>(0,q)
  have cf : Continuous f := continuous_const.prodMk continuous_id
  have all : f '' Z ⊆ R := by rintro _ ⟨q,hq,rfl⟩; exact inc q hq
  obtain ⟨η,η0,room⟩ := (compact.image cf).exists_cthickening_subset_open Ro all
  let K := (Icc (-η) η) ×ˢ Z
  have com : IsCompact K := isCompact_Icc.prod compact
  have kr : K⊆R := by
    rintro ⟨e,q⟩ ⟨he,hq⟩
    have de : dist (e,q) (f q)≤η := by
      rw [Prod.dist_eq,dist_self,dist_zero_right,max_le_iff]
      exact ⟨abs_le.mpr he,η0.le⟩
    exact room (mem_cthickening_of_dist_le (e,q) (f q) η (f '' Z) ⟨q,hq,rfl⟩ de)
  have M1 : ContDiffOn ℝ 1 M R := MS.of_le (by simp)
  have DC := M1.continuousOn_fderiv_of_isOpen Ro (by norm_num)
  obtain ⟨l,dl⟩ := com.exists_bound_of_continuousOn (DC.mono kr)
  refine ⟨η,η0,max 0 l,le_max_left _ _,?_⟩
  intro q hq e he
  have eI : e∈Icc (-η) η := abs_le.mp he
  refine ⟨kr ⟨eI,hq⟩,?_⟩
  let seg := Icc (-η) η ×ˢ ({q}:Set (C30RJointCenter×ℝ×SpaceTimeModel))
  have sub : seg⊆K := fun x hx=>⟨hx.1,(show x.2=q from hx.2) ▸ hq⟩
  have cv : Convex ℝ seg := (convex_Icc _ _).prod (convex_singleton q)
  have dd (x) (hx:x∈seg) : DifferentiableAt ℝ M x :=
    (M1.contDiffAt (Ro.mem_nhds (kr (sub hx)))).differentiableAt (by norm_num)
  have z0 : ((0:ℝ),q)∈seg := ⟨⟨neg_nonpos.mpr η0.le, η0.le⟩,rfl⟩
  have W := Convex.norm_image_sub_le_of_norm_fderiv_le dd
    (fun x hx=>(dl x (sub hx)).trans (le_max_right 0 l)) cv z0 (show (e,q)∈seg from ⟨eI,rfl⟩)
  have D : ‖(e,q)-((0:ℝ),q)‖=|e| := by simp [Prod.norm_def,Real.norm_eq_abs]
  rwa [D,Real.norm_eq_abs] at W




theorem c30r_joint_parameter_divergence_is_the_actual_four_direction_derivative_on_its_frozen_fibre
    (M:C30RJointMetricFamily) (y:C30RJointCenter) (L p e a:ℝ) (z:SpaceTimeModel)
    (F:∀ i,DifferentiableAt ℝ (c30rJointFlux M L p i) (e,y,a,z)):
    c30rJointMean M L p (e,y,a,z)=c30rCornerCutMean (fun w=>M (w.1,y,w.2)) L p (e,a,z) := by
  let I:=fun w:C30RCornerParameter=>((w.1,y,w.2):C30RJointParameter)
  let J:C30RCornerParameter→L[ℝ]C30RJointParameter:=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ×SpaceTimeModel)).prod
      ((0:C30RCornerParameter→L[ℝ]C30RJointCenter).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ×SpaceTimeModel)))
  let w:C30RCornerParameter:=(e,a,z)
  have hi : HasFDerivAt I J w := (ContinuousLinearMap.fst ℝ ℝ (ℝ×SpaceTimeModel)).hasFDerivAt.prodMk
    ((hasFDerivAt_const y w).prodMk (ContinuousLinearMap.snd ℝ ℝ (ℝ×SpaceTimeModel)).hasFDerivAt)
  unfold c30rJointMean c30rCornerCutMean
  congr 1;apply Finset.sum_congr rfl;intro i _
  have df := (F i).hasFDerivAt.comp w hi
  change _=(fderiv ℝ ((c30rJointFlux M L p i)∘I) w) (0,0,eAxis i)
  rw [df.fderiv]
  rfl

/-- One physical compact set can include a *continuum* of original angular
centers while e decreases. Finite coverage by patches of width O(e) is neither
assumed nor used. Output errors refer to the same center and actual cutoff. -/
theorem c30r_common_four_dimensional_curvature_error_for_a_compact_family_of_metrics_and_real_angular_centers
    (G:ℝ→C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ L p:ℝ) (χ:ℝ→ℝ) (cs:ContDiff ℝ ∞ χ)
    (U:Set C30RJointDomain) (uo:IsOpen U) (reg:∀ i j,ContDiffOn ℝ ∞ (fun x=>G x.1 x.2 i j) U) (k:0<κ)
    (W:Set (C30RJointCenter×ℝ×SpaceTimeModel)) (compact:IsCompact W)
    (base:∀ q∈W,(q.1.1,![0,0,q.1.2.1,q.1.2.2])∈U)
    (trace:∀ q∈W,∃ C>0,∃ h:Matrix (Fin 2) (Fin 2) ℝ,0<h.det ∧ G q.1.1 ![0,0,q.1.2.1,q.1.2.2]=c30rRindlerCov C 1 1 h)
    (rad:∀ q∈W,0<q.2.2 1) (sp:∀ q∈W,0<1-(κ*L*p*q.2.1)^2*(q.2.2 1)^(2*p)) :
    ∃ η>0,∃ K≥0,∀ q∈W,∀ e:ℝ,|e|≤η →
      let V := (c30rCornerRegEvent κ q.1.2.1 q.1.2.2 ⁻¹' (c30rJointSlice U q.1.1)) ∩
        (c30rCornerRegEvent κ q.1.2.1 q.1.2.2 ⁻¹' (c30rCornerAngularFoot ⁻¹' (c30rJointSlice U q.1.1)))
      let B:=c30rCornerRatioCut (G q.1.1) κ q.1.2.1 q.1.2.2 χ
      (e,q.2)∈c30rCornerCutRoom B L p V ∧
        |c30rCornerCutMean B L p (e,q.2)-c30rCornerParamMean (G q.1.1) κ q.1.2.1 q.1.2.2 L p (0,q.2)|≤K*|e| := by
  let A:=c30rJointSameCut G κ χ
  let S:=c30rJointGeomRoom κ U
  let R:=c30rJointRoom A L p S
  obtain ⟨so,ms⟩:=c30r_full_parameter_center_and_scale_ratio_cut_preserves_true_joint_smoothness G κ χ cs U uo reg
  obtain ⟨ro,F,P⟩:=c30r_parameter_and_center_deformations_have_one_actual_smooth_four_divergence A L p S so ms
  have at0 (q) (hq:q∈W) : ((0:ℝ),q)∈R ∧
      c30rCornerCutMean (c30rCornerRatioCut (G q.1.1) κ q.1.2.1 q.1.2.2 χ) L p (0,q.2)=
        c30rCornerParamMean (G q.1.1) κ q.1.2.1 q.1.2.2 L p (0,q.2) := by
    obtain ⟨C,c,h,hd,t⟩:=trace q hq
    let Z:Set (ℝ×SpaceTimeModel):={q.2}
    have rd (v) (hv:v∈Z) : 0<v.2 1 := by rw [show v=q.2 from hv];exact rad q hq
    have sa (v) (hv:v∈Z) : 0<1-(κ*L*p*v.1)^2*(v.2 1)^(2*p) := by rw [show v=q.2 from hv];exact sp q hq
    obtain ⟨os,rs⟩:=c30r_joint_geometry_has_its_own_regular_fixed_parameter_slice G q.1.1 U uo reg
    obtain ⟨b,b0,K,K0,est⟩:=c30r_real_ratio_cut_has_uniform_original_model_curvature_error_including_its_own_derivative
      (G q.1.1) κ q.1.2.1 q.1.2.2 L p C χ cs h (c30rJointSlice U q.1.1) os rs (base q hq) t c k hd Z (isCompact_singleton) rd sa
    obtain ⟨inside,eq⟩:=est q.2 (show q.2∈Z from rfl) 0 (by simpa using b0.le)
    refine ⟨inside,?_⟩
    rw [abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at eq
    exact eq
  obtain ⟨η,η0,K,K0,est⟩:=c30r_common_signed_error_while_the_true_metric_and_foot_both_vary _ _ ro P W compact (fun q hq=>(at0 q hq).1)
  have leaf (e:ℝ) (q) (h:(e,q)∈R) : c30rJointMean A L p (e,q)=
      c30rCornerCutMean (c30rCornerRatioCut (G q.1.1) κ q.1.2.1 q.1.2.2 χ) L p (e,q.2) :=
    c30r_joint_parameter_divergence_is_the_actual_four_direction_derivative_on_its_frozen_fibre A q.1 L p e q.2.1 q.2.2
      (fun i=>((F i).contDiffAt (ro.mem_nhds h)).differentiableAt (by simp))
  refine ⟨η,η0,K,K0,?_⟩;intro q hq e he
  obtain ⟨hr,E⟩:=est q hq e he
  rw [leaf e q hr,leaf 0 q (at0 q hq).1,(at0 q hq).2] at E
  exact ⟨hr,E⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_common_four_dimensional_curvature_error_for_a_compact_family_of_metrics_and_real_angular_centers
