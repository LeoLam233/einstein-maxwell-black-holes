import C30RSeat03CornerRoom

open Set Filter Function Matrix Metric
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Uniform signed curvature error on a compact true annular collar. In contrast
to a hypothesized "O(e) curvature budget", the input is only smoothness of the
metric in its actual regular normal coordinates plus its single zero-section trace.
The first jets of the scaled metric, all four graph flux rows, the lower time
term, and a common admissible neighborhood come from these data. -/
theorem c30r_normal_chart_itself_pays_one_uniform_first_order_true_curvature_error
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p C : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (U : Set C30RCornerCoord) (oU : IsOpen U)
    (reg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (base : ![0,0,y₁,y₂]∈U) (trace : G ![0,0,y₁,y₂]=c30rRindlerCov C 1 1 h)
    (c : 0<C) (k : 0<κ) (hd : 0<h.det)
    (Z : Set (ℝ×SpaceTimeModel)) (compact : IsCompact Z)
    (rad : ∀ q∈Z,0<q.2 1)
    (sp : ∀ q∈Z,0<1-(κ*L*p*q.1)^2*(q.2 1)^(2*p)) :
    ∃ η>0,∃ K≥0,∀ q∈Z,∀ e : ℝ,|e|≤η →
      (e,q)∈c30rCornerPhysicalRoom G κ y₁ y₂ L p U ∧
      |c30rCornerParamMean G κ y₁ y₂ L p (e,q)-
        c30rCornerParamMean G κ y₁ y₂ L p (0,q)| ≤ K*|e| := by
  let R := c30rCornerPhysicalRoom G κ y₁ y₂ L p U
  let M := c30rCornerParamMean G κ y₁ y₂ L p
  obtain ⟨Ro,MS⟩ := c30r_same_smooth_regular_wedge_produces_its_own_open_graph_room G κ y₁ y₂ L p U oU reg
  let f : ℝ×SpaceTimeModel→C30RCornerParameter := fun q=>(0,q)
  have cf : Continuous f := continuous_const.prodMk continuous_id
  have all : f '' Z ⊆ R := by
    rintro _ ⟨q,hq,rfl⟩
    exact c30r_original_zero_section_trace_places_its_whole_spacelike_scaled_profile_in_this_room
      G κ y₁ y₂ L p q.1 C h U base trace c k hd q.2 (rad q hq) (sp q hq)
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

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_normal_chart_itself_pays_one_uniform_first_order_true_curvature_error
