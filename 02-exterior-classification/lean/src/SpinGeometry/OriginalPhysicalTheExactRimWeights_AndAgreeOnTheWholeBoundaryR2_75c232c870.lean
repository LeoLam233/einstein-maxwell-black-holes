import C30RSeatSpin.OriginalPhysicalEachActualAngularFaceHasItsOwnRoundDiskAndTrueLocalBoundaryArcR2

/-! Cone the same real boundary coordinates across the original disk.
The centre is paid by the vanishing radius, not by picking an angular
direction there. Every original boundary value is preserved, and the
radius and the boundary direction can both be read back at positive
radius. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Rim" => sphere (0:ℂ) 1
local notation "Disk" => closedBall (0:ℂ) 1

def actualRoundAngularRadialDirection (x : ℂ) (hx : x≠0) : Rim :=
  ⟨‖x‖⁻¹ • x,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne'⟩

theorem actual_round_angular_direction_recovers_the_same_original_positive_ray
    (x : ℂ) (hx : x≠0) :
    ‖x‖ • (actualRoundAngularRadialDirection x hx).val=x := by
  change ‖x‖ • (‖x‖⁻¹ • x)=x
  rw [smul_smul,mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne',one_smul]

theorem actual_round_angular_direction_of_each_true_boundary_point_is_itself_on_every_positive_radius
    (p : Rim) (r : ℝ) (hr : 0<r) :
    ∃ h : r • p.val≠0,actualRoundAngularRadialDirection (r • p.val) h=p := by
  have pn : ‖p.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
  have rn : ‖r • p.val‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,pn,mul_one]
  have nz : r • p.val≠0 := norm_pos_iff.mp (rn.symm ▸ hr)
  refine ⟨nz,Subtype.ext ?_⟩
  change ‖r • p.val‖⁻¹ • (r • p.val)=p.val
  rw [rn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

def actualRoundAngularRadialExtension (b : Rim→ℝ) (z : ℂ) : ℝ := by
  classical
  exact if h : z=0 then 0 else ‖z‖*b (actualRoundAngularRadialDirection z h)

theorem actual_round_disk_radial_extension_preserves_every_true_boundary_coordinate_and_its_positive_ray
    (b : Rim→ℝ) (p : Rim) (r : ℝ) (hr : 0≤r) :
    actualRoundAngularRadialExtension b (r • p.val)=r*b p := by
  obtain rfl|rp := hr.eq_or_lt
  · simp [actualRoundAngularRadialExtension]
  obtain ⟨nz,reads⟩ := actual_round_angular_direction_of_each_true_boundary_point_is_itself_on_every_positive_radius p r rp
  have pn : ‖p.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
  have rn : ‖r • p.val‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,pn,mul_one]
  simp only [actualRoundAngularRadialExtension,dif_neg nz,reads,rn]

theorem the_actual_radial_extension_of_every_continuous_real_rim_weight_is_continuous_even_at_the_original_disc_centre
    (b : Rim→ℝ) (bc : Continuous b) :
    Continuous (actualRoundAngularRadialExtension b) := by
  classical
  let P := ({0} : Set ℂ)ᶜ
  let round (z : P) := actualRoundAngularRadialDirection z.val (fun h=>z.property h)
  have rC : Continuous round := by
    have nc : Continuous (fun z : P=>‖z.val‖) := continuous_norm.comp continuous_subtype_val
    have sc : Continuous (fun z : P=>‖z.val‖⁻¹) :=
      nc.inv₀ (fun z=>(norm_pos_iff.mpr (fun h=>z.property h)).ne')
    exact (sc.smul continuous_subtype_val).subtype_mk _
  have extC : ContinuousOn (actualRoundAngularRadialExtension b) P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have c : Continuous (fun z : P=>‖z.val‖*b (round z)) :=
      (continuous_norm.comp continuous_subtype_val).mul (bc.comp rC)
    have eq : (fun z : P=>‖z.val‖*b (round z)) =
        P.domRestrict (actualRoundAngularRadialExtension b) := by
      funext z
      have nz : z.val≠0 := fun h=>z.property h
      change ‖z.val‖*b (round z)=actualRoundAngularRadialExtension b z.val
      simp only [actualRoundAngularRadialExtension,dif_neg nz,round]
    rwa [eq] at c
  letI : CompactSpace Rim := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  obtain ⟨B,control⟩ := (isCompact_range bc).isBounded.subset_closedBall (0:ℝ)
  let M := max (1:ℝ) B
  have mp : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  have bn (p : Rim) : ‖b p‖≤M := by
    have hx := control (mem_range_self p)
    rw [mem_closedBall,dist_zero_right] at hx
    exact hx.trans (le_max_right _ _)
  have b0 : actualRoundAngularRadialExtension b 0=0 := by simp [actualRoundAngularRadialExtension]
  have grows (z : ℂ) : ‖actualRoundAngularRadialExtension b z‖≤‖z‖*M := by
    by_cases h : z=0
    · subst z
      rw [b0,norm_zero,norm_zero,zero_mul]
    · rw [actualRoundAngularRadialExtension,dif_neg h,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z)]
      exact mul_le_mul_of_nonneg_left (bn _) (norm_nonneg _)
  refine continuous_iff_continuousAt.mpr (fun z=>?_ )
  by_cases nz : z=0
  · subst z
    refine Metric.continuousAt_iff.mpr (fun ε ep=>⟨ε/M,div_pos ep mp,?_⟩)
    intro x hx
    rw [b0,dist_zero_right]
    rw [dist_zero_right] at hx
    exact (grows x).trans_lt ((lt_div_iff₀ mp).mp hx)
  · exact extC.continuousAt (isOpen_compl_singleton.mem_nhds nz)

theorem ActualOriginalRoundAngularCell.the_same_actual_physical_cell_extends_real_boundary_data_with_its_exact_native_radius
    {X : Type*} [TopologicalSpace X] {W : Set X}
    (D : ActualOriginalRoundAngularCell W) (b : frontier W→ℝ) (bc : Continuous b) :
    ∃ F : closure W→ℝ,Continuous F ∧
      (∀ p : Rim,∀ (r : ℝ) (hr : r∈Icc (0:ℝ) 1),
        let v : Disk := ⟨r • p.val,by
          rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
          have pn : ‖p.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
          rw [pn,mul_one]; exact hr.2⟩
        let e : Disk := ⟨p.val,sphere_subset_closedBall p.property⟩
        F (D.disk v)=r*b ⟨(D.disk e).val,(D.exactFrontier e).1 p.property⟩) := by
  let e (p : Rim) : Disk := ⟨p.val,sphere_subset_closedBall p.property⟩
  have eC : Continuous e := continuous_subtype_val.subtype_mk _
  let read (p : Rim) : frontier W := ⟨(D.disk (e p)).val,(D.exactFrontier (e p)).1 p.property⟩
  have rc : Continuous read := (continuous_subtype_val.comp (D.disk.continuous.comp eC)).subtype_mk _
  let F (x : closure W) := actualRoundAngularRadialExtension (b ∘ read) (D.disk.symm x).val
  refine ⟨F,(the_actual_radial_extension_of_every_continuous_real_rim_weight_is_continuous_even_at_the_original_disc_centre
    (b ∘ read) (bc.comp rc)).comp (continuous_subtype_val.comp D.disk.symm.continuous),?_⟩
  intro p r hr
  dsimp only
  unfold F
  rw [D.disk.symm_apply_apply]
  exact actual_round_disk_radial_extension_preserves_every_true_boundary_coordinate_and_its_positive_ray (b ∘ read) p r hr.1

#print axioms actual_round_angular_direction_recovers_the_same_original_positive_ray
#print axioms actual_round_disk_radial_extension_preserves_every_true_boundary_coordinate_and_its_positive_ray
#print axioms the_actual_radial_extension_of_every_continuous_real_rim_weight_is_continuous_even_at_the_original_disc_centre
#print axioms ActualOriginalRoundAngularCell.the_same_actual_physical_cell_extends_real_boundary_data_with_its_exact_native_radius
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
