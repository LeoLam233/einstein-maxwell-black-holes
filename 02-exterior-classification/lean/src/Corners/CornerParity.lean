import C30RSeat03CornerZero
open Set Filter Function Matrix
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The zero-scale curvature is odd in the radial slope even though its
time-normal component is even; that time component has zero *time derivative*
on the exact wedge. No corresponding parity is presumed of the perturbed g. -/
theorem c30r_zero_scale_true_curvature_changes_sign_under_reversal_of_the_radial_barrier
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p a C : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (U : Set C30RCornerCoord) (oU : IsOpen U)
    (reg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U)
    (base : ![0,0,y₁,y₂]∈U) (trace : G ![0,0,y₁,y₂]=c30rRindlerCov C 1 1 h)
    (c : 0<C) (k : 0<κ) (hd : 0<h.det) (z : SpaceTimeModel) (rad : 0<z 1)
    (sp : 0<1-(κ*L*p*a)^2*(z 1)^(2*p)) :
    c30rCornerParamMean G κ y₁ y₂ L p (0,-a,z)= -c30rCornerParamMean G κ y₁ y₂ L p (0,a,z) := by
  let F := c30rCornerParamFlux G κ y₁ y₂ L p
  let O := c30rCornerPhysicalRoom G κ y₁ y₂ L p U
  have ro := (c30r_same_smooth_regular_wedge_produces_its_own_open_graph_room G κ y₁ y₂ L p U oU reg).1
  have oo (b:ℝ) (s:b=a∨b= -a) : (0,b,z)∈O := by
    apply c30r_original_zero_section_trace_places_its_whole_spacelike_scaled_profile_in_this_room G κ y₁ y₂ L p b C h U base trace c k hd z rad
    rcases s with rfl|rfl
    · exact sp
    · simpa [mul_neg,neg_sq] using sp
  have FF := (c30r_desingularized_real_graph_pressure_flux_and_curvature_are_smooth_at_zero_scale
    G κ y₁ y₂ L p U O ro reg (fun _ h=>h.1) (fun _ h=>h.2.1) (fun _ h=>h.2.2.1)
    (fun _ h=>h.2.2.2)).2.1
  have D (b:ℝ) (hb:b=a∨b= -a) (i:Ix4) : DifferentiableAt ℝ (F i) (0,b,z) :=
    ((FF i).contDiffAt (ro.mem_nhds (oo b hb))).differentiableAt (by simp)
  have m (b:ℝ) (x:SpaceTimeModel) : c30rCornerParamMetric G κ y₁ y₂ (0,b,x)=c30rRindlerCov C κ (x 1) h :=
    c30r_zero_scale_of_true_regular_metric_is_the_Rindler_tensor G κ y₁ y₂ C h trace _
  have rz : ∀ᶠ x:SpaceTimeModel in 𝓝 z,0<x 1 :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).continuous.continuousAt.eventually (lt_mem_nhds rad)
  have axis (b:ℝ) (hb:b=a∨b= -a) :
      (fderiv ℝ (F 0) (0,b,z)) (0,0,eAxis 0)=0 := by
    let φ := fun t:ℝ=>((0:ℝ),b,normChartLine z (eAxis 0) t)
    have dz : HasDerivAt φ (0,0,eAxis 0) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (normChartLine_jet z _))
    have DF := (D b hb 0).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) dz (by simp [φ,normChartLine])
    have val : (F 0∘φ)=fun _=>F 0 (0,b,z) := by
      funext t
      have R : (normChartLine z (eAxis 0) t) 1=z 1 := by
        change z 1+t*(eAxis 0 1)=_;simp [eAxis]
      simp only [F,φ,Function.comp_apply,c30rCornerParamFlux,c30rCornerParamPressure,m,c30rCornerParamSlope,R]
    rw [val] at DF
    exact DF.unique (hasDerivAt_const _ _)
  have row (i : Ix4) (hi:i≠0) : (fderiv ℝ (F i) (0,-a,z)) (0,0,eAxis i)=
      -((fderiv ℝ (F i) (0,a,z)) (0,0,eAxis i)) := by
    have val : (fun x:SpaceTimeModel=>F i (0,-a,x))=ᶠ[𝓝 z] fun x=>-(F i (0,a,x)) := by
      filter_upwards [rz] with x pos
      obtain ⟨qt,qr⟩ := c30r_Rindler_two_inverse_columns C κ (x 1) h c k pos hd
      simp [F,c30rCornerParamFlux,c30rCornerParamPressure,m,c30rCornerParamSlope,qt,qr,hi]
      <;> split_ifs <;> ring
    rw [←c30r_corner_first_jet_variation_is_along_the_real_physical_axis (D (-a) (Or.inr rfl) i) i,
      ←c30r_corner_first_jet_variation_is_along_the_real_physical_axis (D a (Or.inl rfl) i) i]
    let E := fun x:SpaceTimeModel=>((0:ℝ),a,x)
    have e : DifferentiableAt ℝ E z :=
      (differentiableAt_const (c:=(0:ℝ))).prodMk ((differentiableAt_const (c:=a)).prodMk differentiableAt_id)
    have D' : DifferentiableAt ℝ ((F i)∘E) z := (D a (Or.inl rfl) i).comp z e
    change (fderiv ℝ _ z) _ = -((fderiv ℝ ((F i)∘E) z) _)
    rw [val.fderiv_eq]
    exact congrArg (fun D:SpaceTimeModel→L[ℝ]ℝ=>D (eAxis i)) D'.hasFDerivAt.neg.fderiv
  unfold c30rCornerParamMean
  change (∑ i:Ix4,(fderiv ℝ (F i) (0,-a,z)) (0,0,eAxis i)) / _ = -((∑ i:Ix4,(fderiv ℝ (F i) (0,a,z)) (0,0,eAxis i)) / _)
  rw [m,m,Fin.sum_univ_four,Fin.sum_univ_four,axis _ (Or.inr rfl),axis _ (Or.inl rfl),
    row 1 (by decide),row 2 (by decide),row 3 (by decide)]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_zero_scale_true_curvature_changes_sign_under_reversal_of_the_radial_barrier
