import C30RSeat03CornerCutTensor
open Set Filter Function Matrix Metric
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

private theorem c30r_corner_uniform_scalar_in_scale
    (M : C30RCornerParameter→ℝ) (R:Set C30RCornerParameter) (Ro : IsOpen R) (MS : ContDiffOn ℝ ∞ M R)
    (Z : Set (ℝ×SpaceTimeModel)) (compact : IsCompact Z) (inc : ∀ q∈Z,((0:ℝ),q)∈R) :
    ∃ η>0,∃ K≥0,∀ q∈Z,∀ e:ℝ,|e|≤η → (e,q)∈R ∧ |M (e,q)-M (0,q)|≤K*|e| := by
  let f : ℝ×SpaceTimeModel→C30RCornerParameter := fun q=>(0,q)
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
  let seg := Icc (-η) η ×ˢ ({q}:Set (ℝ×SpaceTimeModel))
  have sub : seg⊆K := fun x hx=>⟨hx.1,(show x.2=q from hx.2) ▸ hq⟩
  have cv : Convex ℝ seg := (convex_Icc _ _).prod (convex_singleton q)
  have dd (x) (hx:x∈seg) : DifferentiableAt ℝ M x :=
    (M1.contDiffAt (Ro.mem_nhds (kr (sub hx)))).differentiableAt (by norm_num)
  have z0 : ((0:ℝ),q)∈seg := ⟨⟨neg_nonpos.mpr η0.le, η0.le⟩,rfl⟩
  have W := Convex.norm_image_sub_le_of_norm_fderiv_le dd
    (fun x hx=>(dl x (sub hx)).trans (le_max_right 0 l)) cv z0 (show (e,q)∈seg from ⟨eI,rfl⟩)
  have D : ‖(e,q)-((0:ℝ),q)‖=|e| := by simp [Prod.norm_def,Real.norm_eq_abs]
  rwa [D,Real.norm_eq_abs] at W


/-- At fixed scale and amplitude, the entire spatial and time slice is enough to
identify all four true derivatives used in H. No e-derivative is falsely identified. -/
theorem c30r_two_true_four_divergences_agree_on_equal_whole_coordinate_leaf
    (M N:C30RCornerMetricFamily) (L p e a:ℝ) (z:SpaceTimeModel)
    (eq : ∀ x:SpaceTimeModel,M (e,a,x)=N (e,a,x))
    (dm : ∀ i,DifferentiableAt ℝ (c30rCornerCutFlux M L p i) (e,a,z))
    (dn : ∀ i,DifferentiableAt ℝ (c30rCornerCutFlux N L p i) (e,a,z)) :
    c30rCornerCutMean M L p (e,a,z)=c30rCornerCutMean N L p (e,a,z) := by
  unfold c30rCornerCutMean
  rw [eq z]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  have E : (fun x:SpaceTimeModel=>c30rCornerCutFlux M L p i (e,a,x))=fun x=>c30rCornerCutFlux N L p i (e,a,x) := by
    funext x; simp only [c30rCornerCutFlux,c30rCornerCutPressure,eq]
  rw [←c30r_corner_first_jet_variation_is_along_the_real_physical_axis (dm i) i,E,
    c30r_corner_first_jet_variation_is_along_the_real_physical_axis (dn i) i]

/-- This includes the shrinking physical cutoff annulus. The cutoff uses the same
physical angular foot for both endpoints; its derivative contributes to the actual
four-divergence. No cutoff price or curvature budget is an assumption. -/
theorem c30r_real_ratio_cut_has_uniform_original_model_curvature_error_including_its_own_derivative
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p C : ℝ) (χ:ℝ→ℝ) (cs : ContDiff ℝ ∞ χ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (U : Set C30RCornerCoord) (oU : IsOpen U)
    (reg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (base : ![0,0,y₁,y₂]∈U) (trace : G ![0,0,y₁,y₂]=c30rRindlerCov C 1 1 h)
    (c : 0<C) (k : 0<κ) (hd : 0<h.det)
    (Z : Set (ℝ×SpaceTimeModel)) (compact : IsCompact Z) (rad : ∀ q∈Z,0<q.2 1)
    (sp : ∀ q∈Z,0<1-(κ*L*p*q.1)^2*(q.2 1)^(2*p)) :
    let V := (c30rCornerRegEvent κ y₁ y₂ ⁻¹' U) ∩ (c30rCornerRegEvent κ y₁ y₂ ⁻¹' (c30rCornerAngularFoot ⁻¹' U))
    let M := c30rCornerRatioCut G κ y₁ y₂ χ
    ∃ η>0,∃ K≥0,∀ q∈Z,∀ e:ℝ,|e|≤η →
      (e,q)∈c30rCornerCutRoom M L p V ∧
      |c30rCornerCutMean M L p (e,q)-c30rCornerParamMean G κ y₁ y₂ L p (0,q)|≤K*|e| := by
  intro V M
  obtain ⟨vo,ms,same⟩ := c30r_ratio_cut_of_same_real_metric_and_its_own_zero_section_is_a_smooth_true_metric_family
    G κ y₁ y₂ χ cs U oU reg
  obtain ⟨ro,F,S⟩ := c30r_real_angular_cut_tensor_prices_its_own_inv_flux_and_four_dimensional_first_jet M L p V vo ms
  have inG (q) (hq:q∈Z) := c30r_original_zero_section_trace_places_its_whole_spacelike_scaled_profile_in_this_room
    G κ y₁ y₂ L p q.1 C h U base trace c k hd q.2 (rad q hq) (sp q hq)
  have inR (q : ℝ×SpaceTimeModel) (hq:q∈Z) : ((0:ℝ),q)∈c30rCornerCutRoom M L p V := by
    obtain ⟨g,r,d,b⟩ := inG q hq
    have v : ((0:ℝ),q)∈V := by
      exact ⟨g,by change c30rCornerAngularFoot (c30rCornerRegEvent κ y₁ y₂ (0,q))∈U
                  simpa [c30rCornerAngularFoot,c30rCornerRegEvent,c30rCornerScaledMap] using base⟩
    refine ⟨v,r,?_,?_⟩
    · change (c30rCornerRatioCut G κ y₁ y₂ χ (0,q.1,q.2)).det<0
      rwa [same]
    · change 0<c30rCornerCutPressure M L p (0,q.1,q.2)
      simpa only [c30rCornerCutPressure,c30rCornerParamPressure,M,same] using (show 0<c30rCornerParamPressure G κ y₁ y₂ L p (0,q.1,q.2) from b)
  obtain ⟨η,η0,K,K0,est⟩ := c30r_corner_uniform_scalar_in_scale _ _ ro S Z compact inR
  have oo := (c30r_same_smooth_regular_wedge_produces_its_own_open_graph_room G κ y₁ y₂ L p U oU reg).1
  have Fo := (c30r_desingularized_real_graph_pressure_flux_and_curvature_are_smooth_at_zero_scale G κ y₁ y₂ L p U
    (c30rCornerPhysicalRoom G κ y₁ y₂ L p U) oo reg (fun _ h=>h.1) (fun _ h=>h.2.1)
    (fun _ h=>h.2.2.1) (fun _ h=>h.2.2.2)).2.1
  refine ⟨η,η0,K,K0,?_⟩;intro q hq e he
  obtain ⟨hr,E⟩ := est q hq e he
  have model := c30r_two_true_four_divergences_agree_on_equal_whole_coordinate_leaf M
    (c30rCornerParamMetric G κ y₁ y₂) L p 0 q.1 q.2 (same q.1)
    (fun i=>((F i).contDiffAt (ro.mem_nhds (inR q hq))).differentiableAt (by simp))
    (fun i=>((Fo i).contDiffAt (oo.mem_nhds (inG q hq))).differentiableAt (by simp))
  change c30rCornerCutMean M L p (0,q)=c30rCornerParamMean G κ y₁ y₂ L p (0,q) at model
  exact ⟨hr,model ▸ E⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_real_ratio_cut_has_uniform_original_model_curvature_error_including_its_own_derivative
