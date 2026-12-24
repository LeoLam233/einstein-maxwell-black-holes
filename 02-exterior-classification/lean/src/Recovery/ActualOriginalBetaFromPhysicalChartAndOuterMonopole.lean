import integration_tod3.RecoveryActualTrueProductFromSamePairedRotation
import integration_tod3.RecoveryActualGloballyFixedEqualityBranch

/-! The constant in the inverse Einstein--Maxwell rotation is not a
free phase: the derivative from the original registered first field
vanishes along the physical section, and its value is the quotient of
the ORIGINAL two monopoles (including zero total electromagnetic charge). -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford Tod4 StationaryTransform StationaryRicci PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_recovery_zero_registered_complex_potential_has_zero_true_section_derivative
    (P : SpaceTimeModel→ℂ) (ι : SpaceModel→SpaceTimeModel) (y : SpaceModel)
    (p : DifferentiableAt ℝ P (ι y)) (s : DifferentiableAt ℝ ι y)
    (zero : chartPotentialOne P (ι y)=0) :
    HasFDerivAt (P ∘ ι) (0 : SpaceModel→L[ℝ]ℂ) y := by
  let L := fderiv ℝ P (ι y)
  have axes (i : Ix4) : L (eAxis i)=0 := congrFun zero i
  have D : L=0 := by
    apply ContinuousLinearMap.ext
    intro v
    have H := congrArg L (sum_smul_eAxis v)
    rw [map_sum] at H
    simp only [map_smul,axes,smul_zero,Finset.sum_const_zero] at H
    exact H.symm
  have H := p.hasFDerivAt.comp y s.hasFDerivAt
  change HasFDerivAt (P ∘ ι) (L.comp (fderiv ℝ ι y)) y at H
  simpa only [D,ContinuousLinearMap.zero_comp] using H

theorem actual_recovery_zero_differential_of_normed_potential_on_connected_section
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (W : Set M) (Wo : IsOpen W) (Wp : IsPreconnected W) (f : M→Z)
    (fd : ∀ p y,y∈A.halfWrittenTarget W p→
      HasFDerivAt (f ∘ (A.chart p).symm) (0 : SpaceModel→L[ℝ]Z) y) :
    ∀ x∈W,∀ z∈W,f x=f z := by
  let _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp Wp
  let g : W→Z := f ∘ Subtype.val
  have L : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let p := x.val
    let e := A.chart p
    let a := e p
    let V := A.halfWrittenTarget W p
    have aV : a∈V := ⟨e.map_source (A.memSource p),by
      change e.symm (e p)∈W
      rw [e.left_inv (A.memSource p)]
      exact x.property⟩
    obtain ⟨r,r0,br⟩ := Metric.isOpen_iff.mp (A.halfWrittenTarget_open W Wo p) a aV
    let B := Metric.ball a r
    let u := f ∘ e.symm
    have H (y : SpaceModel) (hy : y∈B) : HasFDerivAt u (0 : SpaceModel→L[ℝ]Z) y := fd p y (br hy)
    have bd (y : SpaceModel) (hy : y∈B) : ‖fderiv ℝ u y-(0 : SpaceModel→L[ℝ]Z)‖≤0 := by
      rw [(H y hy).fderiv,sub_zero,norm_zero]
    have e0 (y : SpaceModel) (hy : y∈B) : u y=u a := by
      have D := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le'
        (fun y hy=>(H y hy).differentiableAt) bd (Metric.mem_ball_self r0) hy
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using D) (norm_nonneg _)))
    let U := e.source∩e ⁻¹' B
    have Uo : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have pU : p∈U := ⟨A.memSource p,Metric.mem_ball_self r0⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (Uo.mem_nhds pU)] with z hz
    have zz : z.val∈U := hz
    have D := e0 (e z.val) zz.2
    change f (e.symm (e z.val))=f (e.symm (e p)) at D
    rw [e.left_inv zz.1,e.left_inv (A.memSource p)] at D
    exact D
  intro x hx z hz
  exact L.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨z,hz⟩


theorem actual_recovery_original_beta_from_true_outer_limits
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (W : Set M)
    (Wo : IsOpen W) (Wp : IsPreconnected W) (Φ U : M→ℂ) (nz : ∀x∈W,U x≠0)
    (localRead : ∀ p y,y∈A.halfWrittenTarget W p→
      HasFDerivAt ((fun x=>Φ x/U x) ∘ (A.chart p).symm) (0 : SpaceModel→L[ℝ]ℂ) y)
    (a : ℕ→M) (aW : ∀ n,a n∈W) (r : ℕ→ℝ) (q m : ℂ) (m₀ : m≠0)
    (qEnd : Tendsto (fun n=>(r n:ℂ)*Φ (a n)) atTop (𝓝 q))
    (mEnd : Tendsto (fun n=>(r n:ℂ)*U (a n)) atTop (𝓝 m)) :
    ∀ x∈W,Φ x/U x=q/m ∧ Φ x=(q/m)*U x := by
  let C := fun x=>Φ x/U x
  have fixed (x : M) (hx : x∈W) (z : M) (hz : z∈W) : C x=C z := by
    exact actual_recovery_zero_differential_of_normed_potential_on_connected_section A W Wo Wp C localRead x hx z hz
  intro x hx
  have e (n : ℕ) : Φ (a n)=C x*U (a n) := by
    rw [fixed x hx (a n) (aW n)]
    exact (div_mul_cancel₀ _ (nz _ (aW n))).symm
  have read : Tendsto (fun n=>(r n:ℂ)*Φ (a n)) atTop (𝓝 (C x*m)) :=
    (mEnd.const_mul (C x)).congr' (Eventually.of_forall fun n=>by change C x*((r n:ℂ)*U (a n))=(r n:ℂ)*Φ (a n); rw [e]; ring)
  have value : C x=q/m := (eq_div_iff m₀).2 (tendsto_nhds_unique qEnd read).symm
  exact ⟨value,by rw [←value]; exact (div_mul_cancel₀ _ (nz x hx)).symm⟩

theorem actual_recovery_original_beta_from_registered_zero_and_unit_mass_end
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (W : Set M)
    (Wo : IsOpen W) (Wp : IsPreconnected W) (Φ U : M→ℂ) (nz : ∀x∈W,U x≠0)
    (rows : ∀ p y,y∈A.halfWrittenTarget W p→
      ∃ (ι : SpaceModel→SpaceTimeModel) (φ v : SpaceTimeModel→ℂ),
        DifferentiableAt ℝ ι y ∧ DifferentiableAt ℝ φ (ι y) ∧ DifferentiableAt ℝ v (ι y) ∧
          v (ι y)≠0 ∧ chartPotentialOne (fun z=>φ z/v z) (ι y)=0 ∧
          ((fun x=>Φ x/U x) ∘ (A.chart p).symm)=ᶠ[𝓝 y]((fun z=>φ z/v z) ∘ ι))
    (a : ℕ→M) (aW : ∀ n,a n∈W) (r : ℕ→ℝ) (β : ℂ)
    (qEnd : Tendsto (fun n=>(r n:ℂ)*Φ (a n)) atTop (𝓝 β))
    (unitEnd : Tendsto (fun n=>(r n:ℂ)*U (a n)) atTop (𝓝 1)) :
    ∀ x∈W,Φ x/U x=β ∧ Φ x=β*U x := by
  have D (p : M) (y : SpaceModel) (hy : y∈A.halfWrittenTarget W p) :
      HasFDerivAt ((fun x=>Φ x/U x) ∘ (A.chart p).symm) (0 : SpaceModel→L[ℝ]ℂ) y := by
    obtain ⟨ι,φ,v,ds,df,dv,v0,z,same⟩ := rows p y hy
    exact (actual_recovery_zero_registered_complex_potential_has_zero_true_section_derivative
      (fun t=>φ t/v t) ι y (by simp only [div_eq_mul_inv]; exact df.mul (dv.inv v0)) ds z).congr_of_eventuallyEq same
  simpa only [div_one] using actual_recovery_original_beta_from_true_outer_limits A W Wo Wp Φ U nz
    D a aW r β 1 one_ne_zero qEnd unitEnd

#print axioms actual_recovery_zero_registered_complex_potential_has_zero_true_section_derivative
#print axioms actual_recovery_original_beta_from_true_outer_limits
#print axioms actual_recovery_original_beta_from_registered_zero_and_unit_mass_end
end
end EMClassification.Tod3.Recovery
